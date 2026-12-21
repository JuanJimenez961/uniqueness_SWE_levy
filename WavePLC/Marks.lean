module

public import WavePLC.Stopping

@[expose] public section

/-!
# The mark cutoff and its drift

The drift is computed with χ(z) = z 1_{|z| ≤ 1}. Compensation of the retained
jumps starts at p = 1. In particular p = 1 requires no drift cancellation.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

def cut (n : ℕ) (z : ℝ) := if |z| ≤ n then z else 0

theorem measurable_cut (n : ℕ) : Measurable (cut n) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem cut_le (n : ℕ) (z : ℝ) : |cut n z| ≤ (n : ℝ) := by
  unfold cut
  split <;> simp_all

theorem cut_one : cut 1 = χ := by ext; simp [cut, χ]

def markMass (ξ : Noise d P) (p : ℝ) (n : ℕ) :=
  ∫⁻ z, ‖cut n z‖ₑ ^ p ∂ξ.ν

theorem markMass_fin (hp : 0 < p) (hf : smallMoment ξ.ν p ≠ ∞) (n : ℕ) :
    markMass ξ p n ≠ ∞ := by
  let A := {z : ℝ | |z| ≤ 1}
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  have hbound : (∫⁻ z, A.indicator (fun z => ‖z‖ₑ ^ p) z +
      (large 1).indicator (fun _ => ENNReal.ofReal n ^ p) z ∂ξ.ν) ≠ ∞ := by
    rw [lintegral_add_right _ (measurable_const.indicator (large_meas 1)),
        lintegral_indicator hA, lintegral_indicator_const (large_meas 1)]
    exact ENNReal.add_ne_top.mpr ⟨hf, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) (large_fin ξ le_rfl)⟩
  refine ne_top_of_le_ne_top hbound (lintegral_mono fun z => ?_)
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    apply le_add_right
    apply ENNReal.rpow_le_rpow _ hp.le
    unfold cut
    split <;> simp
  · have hz' : z ∈ large 1 := by simpa [A, large] using hz
    rw [indicator_of_mem hz']
    exact le_add_left (ENNReal.rpow_le_rpow (by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (cut_le _ _)) hp.le)

def shift (p : ℝ) (n : ℕ) (z : ℝ) := (if 1 ≤ p then cut n z else 0) - χ z

def driftCoeff (ξ : Noise d P) (p : ℝ) (n : ℕ) := ξ.b + ∫ z, shift p n z ∂ξ.ν

theorem shift_integrable (h : SmallJumps ξ p) (hn : 1 ≤ n) :
    Integrable (shift p n) ξ.ν := by
  by_cases hp : 1 ≤ p
  · have hm : Measurable (shift p n) := by
      unfold shift
      simp only [hp,↓reduceIte]
      exact (measurable_cut n).sub measurable_χ
    have hg : Integrable ((large 1).indicator (fun _ => (n:ℝ))) ξ.ν :=
      (integrable_indicator_iff (large_meas _)).mpr (integrableOn_const (large_fin ξ le_rfl))
    apply hg.mono hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    by_cases hz : |z| ≤ 1
    · have hn' := hz.trans (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
      simp [shift,hp,χ,cut,hz,hn']
    · have hz' : z ∈ large 1 := by simpa [large] using hz
      simpa [shift,hp,χ,hz,hz',Real.norm_eq_abs] using cut_le n z
  · have hm : Integrable χ ξ.ν := by
      rw [← cut_one]
      refine ⟨(measurable_cut _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lt_top_iff_ne_top]
      simpa [markMass] using markMass_fin (ξ := ξ) zero_lt_one
        (ne_top_of_le_ne_top h.finite (smallMoment_anti _ (not_le.mp hp).le)) 1
    unfold shift
    simp only [hp,↓reduceIte,zero_sub]
    exact hm.neg

theorem driftCoeff_zero (h : SmallJumps ξ p) (hp : p < 1) (n : ℕ) :
    driftCoeff ξ p n = 0 := by
  have he : χ = {z : ℝ | |z| ≤ 1}.indicator (fun z => z) := by
    ext z
    simp [χ,indicator]
  simp only [driftCoeff, shift, not_le.mpr hp, ↓reduceIte, zero_sub, integral_neg, he,
    integral_indicator (measurableSet_le continuous_abs.measurable measurable_const), h.drift hp,
    add_neg_cancel]

theorem drift_correct (h : SmallJumps ξ p) (hn : 1 ≤ n) (x : ℝ) :
    ξ.drift x + (∫ z, adjust p (x * cut n z) (x*z) ∂ξ.ν) = driftCoeff ξ p n * x := by
  have he : (fun z => adjust p (x * cut n z) (x*z)) =
      fun z => x * shift p n z - (χ (x*z) - x * χ z) := by
    ext z
    unfold adjust shift
    split <;> ring
  rw [he,integral_sub ((shift_integrable h hn).const_mul x) (ξ.drift_integrable x),
    integral_const_mul, Noise.drift, driftCoeff]
  ring

/-- One common majorant for the compensated drift and the quadratic criterion. -/
theorem mark_bound (hp : 0 < p) (hp2 : p ≤ 2) (n : ℕ) (x z : ℝ) :
    max ‖adjust p (x * cut n z) (x*z)‖ₑ ((min 1 ‖x*z‖ₑ) ^ (2:ℝ)) ≤
      ‖x‖ₑ ^ p * ‖cut n z‖ₑ ^ p + (large n).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  by_cases hz : |z| ≤ n
  · rw [show cut n z = z from ite_eq_left hz, ← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← eNorm_mul]
    apply le_add_right
    refine max_le ?_ ((ENNReal.rpow_le_rpow_of_exponent_ge (min_le_left _ _) hp2).trans
      (ENNReal.rpow_le_rpow (min_le_right _ _) hp.le))
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    exact ENNReal.ofReal_le_ofReal (abs_adjust_self hp _)
  · rw [indicator_of_mem (show z ∈ large n from not_le.mp hz)]
    apply le_add_left
    refine max_le ?_ ((ENNReal.rpow_le_rpow (min_le_left _ _) (show (0:ℝ) ≤ 2 by norm_num)).trans
      (ENNReal.one_rpow _).le)
    simp only [cut,hz,↓reduceIte,mul_zero,adjust,ite_self,zero_sub,eNorm_neg]
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_one.mpr (abs_χ_le_one _)

/-- The characteristic is integrable on finite windows as soon as the p-th
power of the integrand is. No tail moment of the Lévy measure occurs. -/
theorem char_bound (h : SmallJumps ξ p) (hn : 1 ≤ n) (x : ℝ) :
    ξ.characteristic x ≤ ‖driftCoeff ξ p n‖ₑ * ‖x‖ₑ +
      2 * (‖x‖ₑ ^ p * markMass ξ p n + ξ.ν (large n)) := by
  let A := fun z => ‖x‖ₑ ^ p * ‖cut n z‖ₑ ^ p +
    (large n).indicator (fun _ => (1:ℝ≥0∞)) z
  have ha : (∫⁻ z, A z ∂ξ.ν) = ‖x‖ₑ ^ p * markMass ξ p n + ξ.ν (large n) := by
    unfold A markMass
    rw [lintegral_add_right _ (measurable_const.indicator (large_meas n)),
      lintegral_indicator_const (large_meas n), one_mul,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg h.pos.le eNorm_ne_top)]
  have h1 : ‖ξ.drift x‖ₑ ≤ ‖driftCoeff ξ p n‖ₑ * ‖x‖ₑ + ∫⁻ z, A z ∂ξ.ν := by
    rw [← eNorm_mul, ← drift_correct h hn x]
    refine (show ‖ξ.drift x‖ₑ ≤ ‖ξ.drift x + (∫ z, adjust p (x * cut n z) (x*z) ∂ξ.ν)‖ₑ +
        ‖∫ z, adjust p (x * cut n z) (x*z) ∂ξ.ν‖ₑ by
      simpa only [add_sub_cancel_right] using
        (eNorm_sub_le (a := ξ.drift x + (∫ z, adjust p (x * cut n z) (x*z) ∂ξ.ν))
          (b := (∫ z, adjust p (x * cut n z) (x*z) ∂ξ.ν)))).trans ?_
    exact add_le_add le_rfl ((eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono fun z => (max_le_iff.mp (mark_bound h.pos h.le_two n x z)).1))
  rw [← ha, two_mul, ← add_assoc]
  exact add_le_add h1 (lintegral_mono fun z =>
    (max_le_iff.mp (mark_bound h.pos h.le_two n x z)).2)

end WavePLC
