module

public import WavePLC.Daniell

@[expose] public section

/-!
# Appendix A. The Daniell mean with bounded space-time support

The integration library permits simple fields with deterministic support
of finite volume. Here we restrict the tests to a bounded cylinder, with
its size allowed to vary. Truncating each test on growing cylinders and
using Fatou's lemma proves equality of the two suprema.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Appendix
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {η : ℕ → Clock Ω}

def NonnegativeTime (H : RF d Ω) := ∀ z, H z ≠ 0 → 0 ≤ z.1.1

def cylinder (d n : ℕ) : Set (Point d) := Icc (0:ℝ) (n:ℝ) ×ˢ closedBall (0 : Space d) n

def BoundedSupport (H : RF d Ω) :=
  ∃ n : ℕ, ∀ z, z.1 ∉ cylinder d n → H z = 0

omit [MeasurableSpace Ω] in
theorem BoundedSupport.nonnegative (h : BoundedSupport H) : NonnegativeTime H := by
  obtain ⟨n,hn⟩ := h
  intro z hz
  have hh : z.1 ∈ cylinder d n := by_contra fun he => hz (hn _ he)
  exact hh.1.1

omit [MeasurableSpace Ω] in
theorem NonnegativeTime.sub (h : NonnegativeTime H) (g : NonnegativeTime G) :
    NonnegativeTime (H-G) := by
  intro z hz
  by_cases hH : H z = 0
  · exact g z (fun hg => hz (by simp [hH,hg]))
  · exact h z hH

omit [MeasurableSpace Ω] in
theorem NonnegativeTime.mono (h : NonnegativeTime H) (hd : ∀ z, |G z| ≤ |H z|) :
    NonnegativeTime G := by
  intro z hz
  apply h z
  intro hh
  exact (abs_pos.mpr hz).not_ge ((hd z).trans (by simp [hh]))

def inBox (H : RF d Ω) (n : ℕ) : RF d Ω := (Prod.fst ⁻¹' cylinder d n).indicator H

omit [MeasurableSpace Ω] in
theorem inBox_support (H : RF d Ω) (n : ℕ) : BoundedSupport (inBox H n) :=
  ⟨n,fun z hz => indicator_of_notMem (show z ∉ Prod.fst ⁻¹' cylinder d n from hz) H⟩

theorem inBox_simple (hH : ξ.SimpleField H) (n : ℕ) : ξ.SimpleField (inBox H n) := by
  obtain ⟨hp,hf,S,hm,hs,h⟩ := hH
  have hC : MeasurableSet (cylinder d n) := measurableSet_Icc.prod measurableSet_closedBall
  refine ⟨(ξ.predictableRegion_of_measurable hC).indicator hp,?_,S,hm,hs,fun z hz => ?_⟩
  · classical
    exact finite_range_ite hf finite_range_const
  · exact (indicator_apply_eq_self.mpr (fun _ => h z hz)).trans (h z hz)

omit [MeasurableSpace Ω] in
theorem inBox_eventually (H : RF d Ω) (z : Point d × Ω) (hz : 0 ≤ z.1.1) :
    ∀ᶠ n : ℕ in atTop, inBox H n z = H z := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max z.1.1 ‖z.1.2‖))] with n hn
  have he : z.1 ∈ cylinder d n :=
    ⟨⟨hz,(le_max_left _ _).trans hn⟩,mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hn)⟩
  exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' cylinder d n from he) H

/-- The mean in the PLC notes, using simple values given by finite sums. -/
def boundedMean (ξ : Noise d P) (H : RF d Ω) :=
  ⨆ (F : RF d Ω) (_ : BoundedSupport F) (_ : ∀ z, |F z| ≤ |H z|)
    (J : Ω → ℝ) (_ : ξ.SimpleValue F J), ∫⁻ ω, min 1 ‖J ω‖ₑ ∂P

theorem boundedMean_le (ξ : Noise d P) (H : RF d Ω) :
    boundedMean ξ H ≤ ξ.daniellMean H := by
  refine iSup_le fun F => iSup_le fun _ => iSup_le fun hd =>
    iSup_le fun J => iSup_le fun hJ => ?_
  obtain ⟨hF,hI⟩ := Noise.simple_value_iff.mp hJ
  exact Noise.integral_mean_le hF hd hI

theorem test_le (hH : NonnegativeTime H) (hG : ξ.SimpleField G)
    (hd : ∀ z, |G z| ≤ |H z|) (hi : ξ.IsIntegral G I) :
    (∫⁻ ω, min 1 ‖I ω‖ₑ ∂P) ≤ boundedMean ξ H := by
  let _ := ξ.isProbability
  have hg := hH.mono hd
  have hs := inBox_simple hG
  choose J hj using fun n => ξ.simple_exists _ (hs n)
  have ht : TendstoInMeasure P J atTop I := by
    apply hi.tendsto_of_dominated hG.1 hG.1 hi.1 (fun n => (hs n).1) hj
    · intro n z
      by_cases h : z.1 ∈ cylinder d n <;> simp [inBox,h]
    · intro z
      by_cases hz : G z = 0
      · simp [inBox,indicator,hz]
      · exact tendsto_const_nhds.congr' ((inBox_eventually G z (hg z hz)).mono fun _ h => h.symm)
  obtain ⟨φ,hφ,hlim⟩ := ht.exists_seq_tendsto_ae
  calc
    _ = ∫⁻ ω, liminf (fun n => min 1 ‖J (φ n) ω‖ₑ) atTop ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hlim] with ω hω using (tendsto_const_nhds.min hω.eNorm).liminf_eq.symm
    _ ≤ _ := by
      refine (lintegral_liminf_le' (f := fun n ω => min 1 ‖J (φ n) ω‖ₑ) (u := atTop)
        (fun n => aemeasurable_const.min ((hj _).aemeasurable (hs _).1).eNorm)).trans ?_
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      apply Eventually.of_forall
      intro n
      have hb : ∀ z, |inBox G (φ n) z| ≤ |H z| :=
        fun z => (Noise.abs_indicator_le _ _ z).trans (hd z)
      exact le_iSup_of_le _ (le_iSup_of_le (inBox_support G (φ n)) (le_iSup_of_le hb
        (le_iSup_of_le _ (le_iSup_of_le (Noise.simple_value_iff.mpr ⟨hs (φ n),hj (φ n)⟩)
          le_rfl))))

theorem boundedMean_eq (hH : NonnegativeTime H) (ξ : Noise d P) :
    boundedMean ξ H = ξ.daniellMean H := by
  refine le_antisymm (boundedMean_le ξ H) ?_
  exact iSup_le fun _ => iSup_le fun hG => iSup_le fun hd =>
    iSup_le fun _ => iSup_le fun hi => test_le hH hG hd hi

end WavePLC.Appendix
