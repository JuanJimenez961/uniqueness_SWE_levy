module

public import WavePLC.Appendix.Mean

@[expose] public section

/-!
# Extension from bounded simple fields

The same bounded cylinders can be used for approximants and for tests.
In particular, the wave equation in the main statements uses exactly the
finite-sum extension described in Appendix A.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Appendix
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {η : ℕ → Clock Ω}

theorem mean_limit (hH : ξ.Predictable H) (ha : ξ.admissible H)
    {F : ℕ → RF d Ω} (hb : ∀ n z, |F n z| ≤ |H z|)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 0)) :
    Tendsto (fun n => ξ.daniellMean (F n)) atTop (𝓝 0) := by
  let _ := ξ.isProbability
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  by_cases he : ε = ∞
  · subst ε
    exact Eventually.of_forall fun _ => le_top
  have hsel (n : ℕ) : ∃ G J, ξ.SimpleField G ∧ (∀ z, |G z| ≤ |F n z|) ∧
      ξ.IsIntegral G J ∧ (ε < ξ.daniellMean (F n) → ε < ∫⁻ ω, min 1 ‖J ω‖ₑ ∂P) := by
    by_cases hh : ε < ξ.daniellMean (F n)
    · simp only [Noise.daniellMean,lt_iSup_iff] at hh
      obtain ⟨G,hG,hb,J,hJ,h⟩ := hh
      exact ⟨G,J,hG,hb,hJ,fun _ => h⟩
    · exact ⟨0,0,ξ.simpleField_zero,fun z => by simp,ξ.isIntegral_zero,fun h => (hh h).elim⟩
  choose G J hG hg hJ htest using hsel
  have hconv := Noise.dominated_limit hH ha (fun n => (hG n).1) hJ
    (fun n z => (hg n z).trans (hb n z))
    (fun z => squeeze_zero_norm (fun n => hg n z) (by simpa using (ht z).abs))
  rw [tendstoInMeasure_iff_eNorm] at hconv
  simp only [sub_zero] at hconv
  have hp := ENNReal.half_pos hε.ne'
  have hf : ε / 2 ≠ ∞ := ENNReal.div_ne_top he (by norm_num)
  filter_upwards [(hconv _ hp hf).eventually_le_const hp] with n hn
  apply le_of_not_gt
  intro hn'
  apply (htest n hn').not_ge
  let A := {ω | ε / 2 ≤ ‖J n ω‖ₑ}
  calc
    _ ≤ ∫⁻ ω, ε / 2 + A.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h]
        exact (min_le_left _ _).trans le_add_self
      · rw [indicator_of_notMem h,add_zero]
        exact (min_le_right _ _).trans (le_of_not_ge h)
    _ ≤ ε / 2 + ε / 2 := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
      exact add_le_add le_rfl ((lintegral_indicator_const_le A 1).trans (by simpa using hn))
    _ = ε := ENNReal.add_halves _

/-- Definition with bounded space-time approximants and bounded tests. -/
def BoundedExtension (ξ : Noise d P) (H : RF d Ω) (I : Ω → ℝ) :=
  ∃ (F : ℕ → RF d Ω) (J : ℕ → Ω → ℝ),
    (∀ n, BoundedSupport (F n) ∧ ξ.SimpleValue (F n) (J n)) ∧
    Tendsto (fun n => boundedMean ξ (H - F n)) atTop (𝓝 0) ∧
    TendstoInMeasure P J atTop I

theorem boundedExtension_iff (hH : ξ.Predictable H) (ht : NonnegativeTime H) :
    BoundedExtension ξ H I ↔ ξ.Extension H I := by
  constructor
  · rintro ⟨F,J,hF,hb,hI⟩
    refine ⟨F,J,fun n => (hF n).2,?_,hI⟩
    apply hb.congr' (Eventually.of_forall fun n => ?_)
    rw [Noise.outerMean_eq (hH.sub (Noise.simple_value_iff.mp (hF n).2).1.1)]
    exact boundedMean_eq (ht.sub (hF n).1.nonnegative) ξ
  intro he
  have hi := (Noise.extension_iff_integral hH).mp he
  obtain ⟨S,hS,hs,hlim⟩ := ξ.simple_approximation hH
  let F := fun n => inBox (S n) n
  have hF (n) : ξ.SimpleField (F n) := inBox_simple (hS n) n
  choose J hJ using fun n => ξ.simple_exists _ (hF n)
  have hd (n z) : |H z - F n z| ≤ |H z| := by
    by_cases h : z.1 ∈ cylinder d n
    · simpa [F,inBox,h] using hs n z
    · simp [F,inBox,h]
  have hc (z) : Tendsto (fun n => F n z) atTop (𝓝 (H z)) := by
    by_cases hz : H z = 0
    · have hf (n) : F n z = 0 := by simpa [hz] using hd n z
      simp [hz,hf]
    obtain ⟨k,hk⟩ := exists_nat_gt (max z.1.1 ‖z.1.2‖)
    apply (hlim z).congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have hle := hk.le.trans (show (k:ℝ) ≤ n by exact_mod_cast hn)
    have hy : z.1 ∈ cylinder d n := ⟨⟨ht z hz,(le_max_left _ _).trans hle⟩,
      mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hle)⟩
    simp [F,inBox,hy]
  refine ⟨F,J,fun n => ⟨inBox_support _ _,Noise.simple_value_iff.mpr ⟨hF n,hJ n⟩⟩,?_,
    hi.tendsto_of_dominated hH hH hi.1 (fun n => (hF n).1) hJ hd hc⟩
  have he' := mean_limit (F := fun n => H-F n) hH hi.1 hd
    (fun z => by simpa using (tendsto_const_nhds (x := H z)).sub (hc z))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he' (fun _ => zero_le)
    (fun _ => boundedMean_le ξ _)

theorem waveExtension_iff {G : ℝ → Space d → ℝ} {K : WaveKernel d}
    {σ : ℝ → ℝ} {u : RF d Ω} {a : Point d}
    (hg : GreenFormula K G) (hσ : Measurable σ) (hu : ξ.Predictable u) :
    BoundedExtension ξ (waveInput G σ u a) I ↔ ξ.Extension (waveInput G σ u a) I := by
  rw [hg.input]
  exact boundedExtension_iff (integrand_pred K (hu.comp hσ) a)
    (fun z hz => (kernel_causal _ _ _ z.1 z.2 hz).1.le)

/-- The equation with exactly the bounded-support definition of the
simple tests and approximants. -/
def BoundedMild (ξ : Noise d P) (G : ℝ → Space d → ℝ) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (u : RF d Ω) :=
  ξ.Predictable u ∧ ∀ a : Point d, a.1 ∈ Icc 0 T →
    BoundedExtension ξ (waveInput G σ u a) (fun ω => u (a,ω) - w a)

theorem boundedMild_iff {G : ℝ → Space d → ℝ} {K : WaveKernel d}
    {σ : ℝ → ℝ} {w : Point d → ℝ} {u : RF d Ω}
    (hg : GreenFormula K G) (hσ : Measurable σ) :
    BoundedMild ξ G w σ T u ↔ DaniellMild ξ G w σ T u :=
  ⟨fun h => ⟨h.1,fun a ht => (waveExtension_iff hg hσ h.1).mp (h.2 a ht)⟩,
    fun h => ⟨h.predictable,fun a ht =>
      (waveExtension_iff hg hσ h.predictable).mpr (h.equation a ht)⟩⟩

end WavePLC.Appendix
