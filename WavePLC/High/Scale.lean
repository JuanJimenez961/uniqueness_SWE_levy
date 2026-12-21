module

public import WavePLC.High.Bracket

@[expose] public section

/-!
# The deterministic weight in the moment argument

The application uses the absolute value of the retained mark, set to zero
outside the cone's bounded time-space window. Its square has finite mass
even when the Lévy measure itself has infinite mass near zero.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

structure Scale (ξ : Noise d P) where
  ρ : Mark d → ℝ≥0∞
  cap : ℝ
  meas : Measurable ρ
  bound : ∀ a, ρ a ≤ ‖cap‖ₑ
  finite : (∫⁻ a, ρ a ^ (2:ℝ) ∂ξ.intensity) ≠ ∞

namespace Scale

def μ (b : Scale ξ) := ξ.intensity.withDensity (fun a => b.ρ a ^ (2:ℝ))

instance finiteScale (b : Scale ξ) : IsFiniteMeasure b.μ := by
  constructor
  rw [μ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact lt_top_iff_ne_top.mpr b.finite

def charge (b : Scale ξ) (p : ℝ) (V : MarkField d Ω) :=
  ∫⁻ ω, cost b.μ p (V ω) ∂P

def Major (b : Scale ξ) (R V : MarkField d Ω) : Prop :=
  ∀ ω a, ‖R ω a‖ₑ ≤ b.ρ a * ‖V ω a‖ₑ

variable {b : Scale ξ} {V : MarkField d Ω} {J : RF d Ω}

theorem Major.prior (hm : b.Major R V) (t : ℝ) : b.Major (prior R t) V :=
  fun ω a => (prior_le R t ω a).trans (hm ω a)

theorem Major.mixed (hm : b.Major R V) (J : RF d Ω) :
    b.Major (mixed R J) (mixed V J) := by
  intro ω a
  rw [High.mixed,High.mixed,eNorm_mul,eNorm_mul,← mul_assoc]
  exact mul_le_mul_left (hm ω a) _

theorem Major.square (hm : b.Major R V) :
    b.Major (squared R) (fun ω a => b.cap * V ω a ^ 2) := by
  intro ω a
  rw [squared,eNorm_pow,eNorm_mul,eNorm_pow,← mul_assoc]
  refine (pow_le_pow_left' (hm ω a) 2).trans ?_
  rw [mul_pow,pow_two]
  exact mul_le_mul_left (mul_le_mul_right (b.bound a) _) _

theorem charge_square (b : Scale ξ) (hp : 0 < p) (V : MarkField d Ω) :
    b.charge p (fun ω a => b.cap * V ω a ^ 2) = ‖b.cap‖ₑ ^ p * b.charge (2*p) V := by
  rw [charge,charge,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)]
  apply lintegral_congr
  intro ω
  rw [cost_smul hp]
  simp only [cost,eNorm_pow,ENNReal.rpow_mul,ENNReal.rpow_two]

theorem Major.density (hm : b.Major R V) (hv : Measurable (Function.uncurry V)) (ω : Ω) :
    (∫⁻ a, ‖R ω a‖ₑ ^ (2:ℝ) ∂ξ.intensity) ≤ cost b.μ 2 (V ω) := by
  rw [cost,μ,lintegral_withDensity_eq_lintegral_mul _ (b.meas.pow_const (2:ℝ))
      ((show Measurable (V ω) from hv.comp measurable_prodMk_left).eNorm.pow_const (2:ℝ))]
  refine lintegral_mono fun a => ?_
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact ENNReal.rpow_le_rpow (hm ω a) (by norm_num)

theorem Major.drift (hm : b.Major R V) (hv : Measurable (Function.uncurry V))
    (hp : 1 ≤ p) :
    cost P p (fun ω => ∫ a, squared R ω a ∂ξ.intensity) ≤
      b.μ univ ^ (p - 1) * b.charge (2*p) V := by
  have hp' := zero_lt_one.trans_le hp
  rw [charge,← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr hp) (measure_ne_top _ _))]
  apply lintegral_mono
  intro ω
  have hv' : Measurable (V ω) := hv.comp measurable_prodMk_left
  have h1 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := b.μ)
    zero_lt_one hp (hv'.pow_const (2:ℕ)).aestronglyMeasurable
  simp only [eLpNorm',ENNReal.rpow_one,div_one,eNorm_pow,← ENNReal.rpow_two] at h1
  have h2 : ‖∫ a, squared R ω a ∂ξ.intensity‖ₑ ≤ cost b.μ 2 (V ω) := by
    have h := hm.density hv ω
    simp only [ENNReal.rpow_two] at h
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simpa only [squared,eNorm_pow] using h
  have h3 := ENNReal.rpow_le_rpow (h2.trans h1) hp'.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    one_div_mul_cancel hp'.ne',ENNReal.rpow_one,sub_mul,one_mul,one_div_mul_cancel hp'.ne',mul_comm] at h3
  simpa only [cost,ENNReal.rpow_mul] using h3

theorem mixed_meas (hv : Measurable (Function.uncurry V)) (hJ : ξ.Predictable J) :
    Measurable (Function.uncurry (mixed V J)) :=
  hv.mul (hJ.measurable.comp (measurable_snd.fst.prodMk measurable_fst))

private theorem young {ε : ℝ≥0∞} (he : ε ≠ 0) (hf : ε ≠ ∞) (x y : ℝ≥0∞) :
    x*y ≤ ε*y^2 + ε⁻¹*x^2 := by
  rw [sq,sq,← mul_assoc,← mul_assoc]
  rcases le_total x (ε*y) with h|h
  · exact (mul_le_mul_left h y).trans le_self_add
  · have h' : y ≤ ε⁻¹*x := by
      refine le_trans ?_ (mul_le_mul_right h ε⁻¹)
      rw [ENNReal.inv_mul_cancel_left he hf]
    rw [mul_comm x y]
    exact (mul_le_mul_left h' x).trans le_add_self

theorem charge_mixed (b : Scale ξ) (hv : Measurable (Function.uncurry V))
    (hJ : ξ.Predictable J) (hp : 0 < p) {M ε : ℝ≥0∞}
    (hj : ∀ y, cost P (2*p) (atPoint J y) ≤ M) (he : ε ≠ 0) (hf : ε ≠ ∞) :
    b.charge p (mixed V J) ≤ ε * (b.μ univ * M) + ε⁻¹ * b.charge (2*p) V := by
  let _ := ξ.isProbability
  let L := fun (ω : Ω) (a : Mark d) => J (a.1,ω)
  have hl : Measurable (Function.uncurry L) :=
    hJ.measurable.comp (measurable_snd.fst.prodMk measurable_fst)
  have h1 : b.charge (2*p) L ≤ b.μ univ * M := by
    unfold charge cost
    rw [lintegral_lintegral_swap (hl.eNorm.pow_const (2*p)).aemeasurable,mul_comm (b.μ univ),
      ← lintegral_const]
    exact lintegral_mono (fun a => hj a.1)
  apply le_trans _ (add_le_add_left (mul_le_mul_right h1 ε) _)
  unfold charge cost
  have hV : Measurable (fun ω => ∫⁻ a, ‖V ω a‖ₑ ^ (2*p) ∂b.μ) :=
    (hv.eNorm.pow_const (2*p)).lintegral_prod_right'
  rw [← lintegral_const_mul' _ _ hf,← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr he),
    ← lintegral_add_right _ (hV.const_mul ε⁻¹)]
  apply lintegral_mono
  intro ω
  have hv' : Measurable (V ω) := hv.comp measurable_prodMk_left
  dsimp only
  rw [← lintegral_const_mul' _ _ hf,← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr he),
    ← lintegral_add_right _ ((hv'.eNorm.pow_const (2*p)).const_mul ε⁻¹)]
  apply lintegral_mono
  intro a
  dsimp only [mixed,L]
  rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hp.le,mul_comm (2:ℝ) p,
    ENNReal.rpow_mul,ENNReal.rpow_mul,ENNReal.rpow_two,ENNReal.rpow_two]
  exact young he hf _ _

end Scale
end WavePLC.High
