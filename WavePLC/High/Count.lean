module

public import WavePLC.High.Window
public import WavePLC.Weight

@[expose] public section

/-!
# A finite bound before absorption

A bounded marked function on a finite-intensity window is controlled by
the number of points there. This preliminary bound depends on the window.
It justifies the later subtraction of a finite supremum.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

open Real

private theorem poisson_power_finite (r : ℝ≥0) (hp : 0 < p) :
    (∑' k : ℕ, (k:ℝ≥0∞) ^ p * poissonMeasure r {k}) ≠ ∞ := by
  let s : ℝ≥0 := ⟨(r:ℝ) * exp p, by positivity⟩
  let C := ENNReal.ofReal (exp ((s:ℝ) - r))
  have hm : ∑' k : ℕ, poissonMeasure s {k} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure s) (fun _ => (1:ℝ≥0∞))).symm
  have ht : (∑' k : ℕ, C * poissonMeasure s {k}) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left,hm,mul_one]
    exact ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ht (tsum_le_tsum ?_)
  intro k
  have hk : (k:ℝ) ^ p ≤ exp p ^ k := by
    rw [← Real.exp_nat_mul,Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity)
      (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) hp.le
  have he : exp ((s:ℝ)-r) * exp (-(s:ℝ)) = exp (-(r:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [C]
  rw [poissonMeasure_singleton,poissonMeasure_singleton, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
  rw [← he,show (s:ℝ) ^ k = (r:ℝ) ^ k * exp p ^ k from mul_pow _ _ _]
  exact le_of_eq (by ring)

theorem Window.count_power (h : Window ξ W) (hp : 0 < p) :
    (∫⁻ ω, ξ.N ω W ^ p ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  let r := (ξ.intensity W).toNNReal
  let D := fun k : ℕ => {ω | ξ.N ω W = (k:ℝ≥0∞)}
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact disjoint_left.mpr (fun ω hi hj =>
      hij (Nat.cast_injective (R := ℝ≥0∞) (hi.symm.trans hj)))
  have hm (k) : MeasurableSet (D k) :=
    measurableSet_eq_fun ((Measure.measurable_coe h.meas).comp ξ.measurable) measurable_const
  have hu : (⋃ k, D k) =ᵐ[P] univ := by
    filter_upwards [ξ.ae_nat_count h.meas h.pos h.fin] with ω hw
    exact ⟨fun _ => mem_univ _, fun _ => (mem_iUnion (s := D) (x := ω)).mpr hw⟩
  have he (k : ℕ) : (∫⁻ ω in D k, ξ.N ω W ^ p ∂P) = (k:ℝ≥0∞) ^ p * poissonMeasure r {k} := by
    have hl : P (D k) = poissonMeasure r {k} := by
      simpa [D,r] using ξ.count_law 0 MeasurableSet.univ h.meas h.pos h.fin k
    rw [setLIntegral_congr_fun (g := fun _ => (k:ℝ≥0∞) ^ p) (hm k)
      (fun ω hw => congrArg (fun z : ℝ≥0∞ => z ^ p) hw),setLIntegral_const,hl]
  rw [← setLIntegral_univ, ← setLIntegral_congr hu,lintegral_iUnion hm hd]
  simp_rw [he]
  exact poisson_power_finite r hp

/-- Bounded integrands supported on one common window. -/
structure Test (W : Set (Mark d)) (K : ℝ≥0∞) (R : MarkField d Ω) : Prop where
  bound : ∀ ω a, ‖R ω a‖ₑ ≤ K
  support : ∀ ω a, a ∉ W → R ω a = 0

variable {K : ℝ≥0∞}

omit [MeasurableSpace Ω] in
theorem Test.norm_integral (h : Test W K R) (ω : Ω) (hm : MeasurableSet W)
    (μ : Measure (Mark d)) :
    (∫⁻ a, ‖R ω a‖ₑ ∂μ) ≤ K * μ W := by
  rw [← lintegral_indicator_const hm]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ W
  · rw [indicator_of_mem ha]
    exact h.bound ω a
  · simp [ha,h.support ω a ha]

theorem Test.first (hw : Window ξ W) (h : Test W K R) (hk : K ≠ ∞) :
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun ω => h.norm_integral ω hw.meas ξ.intensity)
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.mul_ne_top hk hw.fin

def crude (ξ : Noise d P) (W : Set (Mark d)) (K : ℝ≥0∞) (ω : Ω) :=
  K * (ξ.N ω W + ξ.intensity W)

theorem crude_meas (hw : Window ξ W) (K : ℝ≥0∞) : Measurable (crude ξ W K) :=
  measurable_const.mul (((Measure.measurable_coe hw.meas).comp ξ.measurable).add measurable_const)

theorem Test.crude_bound (h : Test W K R) (hw : Window ξ W) (ω : Ω) :
    ‖ξ.centered R ω‖ₑ ≤ crude ξ W K ω := by
  rw [crude,mul_add]
  exact eNorm_sub_le.trans (add_le_add
    ((eNorm_integral_le_lintegral_eNorm _).trans (h.norm_integral ω hw.meas _))
    ((eNorm_integral_le_lintegral_eNorm _).trans (h.norm_integral ω hw.meas _)))

theorem crude_fin (hw : Window ξ W) (hk : K ≠ ∞) (hp : 0 < p) :
    (∫⁻ ω, crude ξ W K ω ^ p ∂P) ≠ ∞ := by
  let _ := ξ.isProbability
  have hc : (∫⁻ ω, 2 ^ p * (ξ.N ω W ^ p + ξ.intensity W ^ p) ∂P) ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (two_power_fin hp),
      lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact ENNReal.mul_ne_top (two_power_fin hp) (ENNReal.add_ne_top.mpr
      ⟨hw.count_power hp,ENNReal.rpow_ne_top_of_nonneg hp.le hw.fin⟩)
  simp only [crude,ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le hk)]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le hk)
    (ne_top_of_le_ne_top hc (lintegral_mono fun _ => sum_power hp le_rfl))

end WavePLC.High
