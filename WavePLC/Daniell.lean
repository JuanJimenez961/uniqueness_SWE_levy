module

public import WavePLC.Dimensions

@[expose] public section

/-!
# The mild equation in terms of finite sums

The stochastic integral in the paper is defined by extension of simple
integrands. The equivalence below uses the Daniell criterion and extension
theorem of LevyIntegration. We also check the spatial sign of the Green
function and the interpretation of the stopped expectation.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {K : WaveKernel d} {G : ℝ → Space d → ℝ} {L : ℝ≥0}

/-- The integrand G(t-s,x-y) σ(u(s,y)) at the output a = (t,x). -/
def waveInput (G : ℝ → Space d → ℝ) (σ : ℝ → ℝ) (u : RF d Ω) (a : Point d) : RF d Ω :=
  fun z => if 0 < z.1.1 ∧ z.1.1 < a.1
    then G (a.1-z.1.1) (a.2-z.1.2) * σ (u z) else 0

structure DaniellMild (ξ : Noise d P) (G : ℝ → Space d → ℝ) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (u : RF d Ω) : Prop where
  predictable : ξ.Predictable u
  equation : ∀ a : Point d, a.1 ∈ Icc 0 T →
    ξ.Extension (waveInput G σ u a) (fun ω => u (a,ω) - w a)

def GreenFormula (K : WaveKernel d) (G : ℝ → Space d → ℝ) :=
  ∀ (a : Point d) (s : ℝ) (y : Space d), 0 < s → s < a.1 →
    K.val a (s,y) = G (a.1-s) (a.2-y)

theorem greenFormula_one : GreenFormula waveOne greenOne := by
  intro a s y hs _
  rw [waveOne_slice a hs]
  simp only [greenOne,norm_sub_rev y a.2]

theorem greenFormula_two : GreenFormula waveTwo greenTwo := by
  intro a s y hs _
  rw [waveTwo_slice a hs]
  simp only [greenTwo,norm_sub_rev y a.2]

omit [MeasurableSpace Ω] in
theorem GreenFormula.input (hg : GreenFormula K G) (u : RF d Ω)
    (σ : ℝ → ℝ) (a : Point d) :
    waveInput G σ u a = integrand K (σ ∘ u) a := by
  funext z
  by_cases ht : 0 < z.1.1 ∧ z.1.1 < a.1
  · rw [waveInput,ite_eq_left ht,integrand,← hg a _ _ ht.1 ht.2]
    rfl
  · have hz : K.val a z.1 = 0 := by
      by_contra hn
      have he := K.causal _ _ hn
      exact ht ⟨he.1,he.lt⟩
    simp [waveInput,ht,integrand,hz]

theorem daniell_iff (hg : GreenFormula K G) (hl : LipschitzWith L σ) :
    DaniellMild ξ G w σ T u ↔ IsMildSolution ξ K w σ T u := by
  have hh (hu : ξ.Predictable u) (a : Point d) :
      ξ.Extension (waveInput G σ u a) (fun ω => u (a,ω) - w a) ↔
        ξ.IsIntegral (integrand K (σ ∘ u) a) (fun ω => u (a,ω) - w a) := by
    rw [hg.input]
    exact Noise.extension_iff_integral (integrand_pred K (hu.comp hl.continuous.measurable) a)
  exact ⟨fun h => ⟨h.predictable,fun a ht => (hh h.predictable a).mp (h.equation a ht)⟩,
    fun h => ⟨h.predictable,fun a ht => (hh h.predictable a).mpr (h.equation a ht)⟩⟩

theorem stoppedCost_eq (hτ : IsStoppingTime ξ.F τ) (hp : 0 < p)
    (u : RF d Ω) (a : Point d) :
    stoppedCost P τ p u a =
      cost P p ((before τ a.1).indicator (atPoint u a)) :=
  (cost_indicator hp (before_meas hτ _) _).symm

/-- A modification gives equality for the product measure on the time slab.
The exceptional event in the hypothesis can depend on the observation point. -/
theorem Modification.product [IsProbabilityMeasure P] (h : Modification P T u v)
    (hu : Measurable u) (hv : Measurable v) :
    u =ᵐ[((base d).restrict {a | a.1 ∈ Icc 0 T}).prod P] v := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu hv)).mpr
  filter_upwards [ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with a ha
  exact h a ha

theorem Modification.inputs [IsProbabilityMeasure P] (h : Modification P T u v)
    (hu : Measurable u) (hv : Measurable v) (hσ : Measurable σ)
    (K : WaveKernel d) {a : Point d} (ha : a.1 ∈ Icc 0 T) :
    integrand K (σ ∘ u) a =ᵐ[(base d).prod P] integrand K (σ ∘ v) a := by
  have hm {H : RF d Ω} (hH : Measurable H) : Measurable (integrand K (σ ∘ H) a) :=
    ((K.meas a).comp measurable_fst).mul (hσ.comp hH)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hm hu) (hm hv))).mpr
  apply ae_of_all
  intro y
  by_cases hy : K.val a y = 0
  · exact ae_of_all _ fun ω => by simp [integrand,hy]
  have he := K.causal _ _ hy
  filter_upwards [h y ⟨he.1.le,he.lt.le.trans ha.2⟩] with ω hω
  exact congrArg (fun r => K.val a y * σ r) hω

theorem Modification.integrals (h : Modification P T u v) (hu : ξ.Predictable u)
    (hv : ξ.Predictable v) (hσ : Measurable σ) {a : Point d} (ha : a.1 ∈ Icc 0 T)
    {I J : Ω → ℝ} (hi : ξ.IsIntegral (integrand K (σ ∘ u) a) I)
    (hj : ξ.IsIntegral (integrand K (σ ∘ v) a) J) : I =ᵐ[P] J := by
  let _ := ξ.isProbability
  exact hi.congr_ae hj (integrand_pred K (hu.comp hσ) a) (integrand_pred K (hv.comp hσ) a)
    (h.inputs hu.measurable hv.measurable hσ K ha)

end WavePLC
