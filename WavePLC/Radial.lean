module

public import WavePLC.Power
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# The planar wave kernel

The singular circle is excluded. In polar coordinates the substitution
u = r² − s² reduces the spatial power integral to a one-dimensional
power with exponent −p/2. Both integrability and its value are proved.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

open Real

def greenTwo (r : ℝ) (x : Space 2) : ℝ :=
  if ‖x‖ < r then (2 * π * √(r^2 - ‖x‖^2))⁻¹ else 0

private def radial (r p s : ℝ) := s * (r^2 - s^2) ^ (-(p/2))

private theorem radial_eval {r p : ℝ} (hr : 0 < r) (hp : p < 2) :
    IntegrableOn (radial r p) (Ioo 0 r) ∧
      (∫ s in Ioo 0 r, radial r p s) = r ^ (2 - p) / (2 - p) := by
  let f : ℝ → ℝ := fun s => r^2 - s^2
  let g : ℝ → ℝ := fun s => s ^ (-(p/2))
  let f' : ℝ → ℝ := fun s => -(2*s)
  have hd : ∀ x ∈ Ioo (min 0 r) (max 0 r), HasDerivAt f (f' x) x := by
    intro x _
    simpa [f, f'] using (hasDerivAt_pow 2 x).const_sub (r^2)
  have hn : ∀ x ∈ Ioo (min 0 r) (max 0 r), f' x ≤ 0 := by
    intro x hx
    rw [min_eq_left hr.le] at hx
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (le_of_lt hx.1))
  have hcont : ContinuousOn f (uIcc 0 r) := by unfold f; fun_prop
  have hp' : -1 < -(p/2) := by linarith
  have he : radial r p = fun s => (-1/2 : ℝ) * ((g ∘ f) s * f' s) := by
    ext s
    simp only [radial,g,f,f',Function.comp_apply]
    ring
  constructor
  · rw [he,← intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
    have h := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
      (g := g) hcont hd hn).mpr (intervalIntegral.intervalIntegrable_rpow' hp')
    exact h.const_mul _
  · rw [he,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos hcont hd hn]
    simp only [g, f, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_self]
    rw [integral_rpow (Or.inl hp'), Real.zero_rpow (by linarith),
      ← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat, show (2:ℝ) * (-(p/2)+1) = 2-p by ring]
    rw [show -(p/2) + 1 = (2-p)/2 by ring, div_div_eq_mul_div]
    ring

private def profile (r p : ℝ) := (Iio r).indicator fun s : ℝ =>
  ((2 * π) ^ p)⁻¹ * (r^2 - s^2) ^ (-(p/2))

theorem greenTwo_nonneg (r : ℝ) (x : Space 2) : 0 ≤ greenTwo r x := by
  unfold greenTwo
  split <;> positivity

private theorem profile_eq {p : ℝ} (hp : 0 < p) (r : ℝ) (x : Space 2) :
    greenTwo r x ^ p = profile r p ‖x‖ := by
  by_cases hx : ‖x‖ < r
  · have h : 0 ≤ r^2 - ‖x‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx.le _)
    rw [greenTwo, ite_eq_left hx,profile,indicator_of_mem (mem_Iio.mpr hx),
      Real.inv_rpow (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow,← Real.rpow_mul h, Real.rpow_neg h,
      show (1:ℝ)/2 * p = p/2 by ring, mul_inv]
  · simp [greenTwo,profile,hx,Real.zero_rpow hp.ne']

private theorem radial_profile (r p : ℝ) :
    (fun s => s * profile r p s) = (Iio r).indicator (fun s =>
      ((2 * π) ^ p)⁻¹ * radial r p s) := by
  ext s
  by_cases h : s < r <;> simp [profile,radial,h]
  ring

theorem greenTwo_power_integrable {p r : ℝ} (hp : 0 < p) (hp2 : p < 2) (hr : 0 < r) :
    Integrable (fun x => greenTwo r x ^ p) := by
  simp_rw [profile_eq hp]
  rw [integrable_fun_norm_addHaar]
  simp only [Space,finrank_euclideanSpace_fin,Nat.reduceSub,pow_one,smul_eq_mul]
  rw [radial_profile, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  exact (radial_eval hr hp2).1.integrable.const_mul _

theorem greenTwo_mass {p r : ℝ} (hp : 0 < p) (hp2 : p < 2) (hr : 0 < r) :
    cost volume p (greenTwo r) =
      ENNReal.ofReal ((2 * π) ^ (1-p) * (r ^ (2-p) / (2-p))) := by
  have he : cost volume p (greenTwo r) =
      ENNReal.ofReal (∫ x, greenTwo r x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal (greenTwo_power_integrable hp hp2 hr)
      (ae_of_all _ fun x => Real.rpow_nonneg (greenTwo_nonneg _ _) _)]
    apply lintegral_congr
    intro x
    simp only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (greenTwo_nonneg r x),
      ENNReal.ofReal_rpow_of_nonneg (greenTwo_nonneg _ _) hp.le]
  rw [he]
  simp_rw [profile_eq hp]
  rw [integral_fun_norm_addHaar]
  simp only [Space,finrank_euclideanSpace_fin,Nat.reduceSub,pow_one,smul_eq_mul]
  rw [radial_profile,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    integral_const_mul,(radial_eval hr hp2).2, Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal Real.pi_pos.le,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [Real.rpow_sub (by positivity : 0 < 2*π),Real.rpow_one]
  congr 1
  ring

end WavePLC
