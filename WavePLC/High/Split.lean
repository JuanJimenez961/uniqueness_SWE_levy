module

public import WavePLC.High.Estimate

@[expose] public section

/-!
# An integral identity for powers strictly between 2 and q

To prove the moment estimate for every real p > 2 we split the input at
height t. The larger values use the second moment and the smaller ones
use a higher, dyadic moment. Integration in t recovers the p-th moment.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {p q t x : ℝ}

def term (p r t x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (p-r-1)) * ‖x‖ₑ ^ r

def test (p q t x : ℝ) := min (term p 2 t x) (term p q t x)

def splitFactor (p q : ℝ) :=
  ENNReal.ofReal ((p-2)⁻¹) + ENNReal.ofReal ((q-p)⁻¹)

theorem splitFactor_fin (p q : ℝ) : splitFactor p q ≠ ∞ := by unfold splitFactor; finiteness

theorem splitFactor_pos (hp : 2 < p) (q : ℝ) : 0 < splitFactor p q :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sub_pos.mpr hp))) le_self_add

private theorem term_pair (hq : 2 ≤ q) (ht : 0 < t) (p x : ℝ) :
    ∃ A : ℝ≥0∞, term p 2 t x = A * ENNReal.ofReal t ^ (q-2) ∧
      term p q t x = A * ENNReal.ofReal |x| ^ (q-2) := by
  refine ⟨ENNReal.ofReal (t ^ (p-q-1)) * ‖x‖ₑ ^ (2:ℝ), ?_, ?_⟩
  · unfold term
    rw [show p - 2 - 1 = p - q - 1 + (q-2) by ring, Real.rpow_add ht,
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ENNReal.ofReal_rpow_of_pos ht]
    ring
  · unfold term
    rw [← Real.eNorm_eq_ofReal_abs, mul_assoc, ← ENNReal.rpow_add_of_nonneg
      (2:ℝ) (q-2) (by norm_num) (by linarith), add_sub_cancel]

theorem test_large (hq : 2 ≤ q) (ht : 0 < t) (hx : t ≤ |x|) (p : ℝ) :
    test p q t x = term p 2 t x := by
  obtain ⟨A,h2,hq'⟩ := term_pair hq ht p x
  apply min_eq_left
  rw [h2,hq']
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (sub_nonneg.mpr hq)) _

theorem test_small (hq : 2 ≤ q) (ht : 0 < t) (hx : |x| ≤ t) (p : ℝ) :
    test p q t x = term p q t x := by
  obtain ⟨A,h2,hq'⟩ := term_pair hq ht p x
  apply min_eq_right
  rw [h2,hq']
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (sub_nonneg.mpr hq)) _

private theorem left_integral (hp : 2 < p) (hx : 0 < x) :
    (∫⁻ t in Ioc 0 x, ENNReal.ofReal (t ^ (p-2-1))) =
      ENNReal.ofReal (x ^ (p-2) / (p-2)) := by
  have h : -1 < p-2-1 := by linarith
  have hh : IntervalIntegrable (fun t : ℝ => t ^ (p-2-1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' h
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun t : ℝ => t ^ (p-2-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hh.1.integrable hn, ← intervalIntegral.integral_of_le hx.le,
    integral_rpow (.inl h), sub_add_cancel, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), sub_zero]

private theorem right_integral (hq : p < q) (hx : 0 < x) :
    (∫⁻ t in Ioi x, ENNReal.ofReal (t ^ (p-q-1))) =
      ENNReal.ofReal (x ^ (p-q) / (q-p)) := by
  have h : p-q-1 < -1 := by linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioi x)] (fun t : ℝ => t ^ (p-q-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hx.trans ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h hx).integrable hn,
    integral_Ioi_rpow_of_lt h hx, sub_add_cancel, neg_div, ← div_neg, neg_sub]

private theorem restore_power (hx : 0 < |x|) (p r d : ℝ) (hd : 0 < d) :
    ENNReal.ofReal (|x| ^ (p-r) / d) * ‖x‖ₑ ^ r = ENNReal.ofReal d⁻¹ * ‖x‖ₑ ^ p := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_pos hx,
    ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv, mul_right_comm,
    ← Real.rpow_add hx,sub_add_cancel,mul_comm]

theorem test_integral (hp : 2 < p) (hq : p < q) (x : ℝ) :
    (∫⁻ t in Ioi 0, test p q t x) = splitFactor p q * ‖x‖ₑ ^ p := by
  have h2 := (show (0:ℝ) < 2 by norm_num)
  have hr := hp.le.trans hq.le
  by_cases hz : x = 0
  · simp [hz,test,term,ENNReal.zero_rpow_of_pos h2,
      ENNReal.zero_rpow_of_pos (h2.trans hp)]
  have hx := abs_pos.mpr hz
  rw [← Ioc_union_Ioi_eq_Ioi hx.le, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl),
    setLIntegral_congr_fun (g := fun t => term p 2 t x) measurableSet_Ioc
      (fun _ h => test_large hr h.1 h.2 p),
    setLIntegral_congr_fun (g := fun t => term p q t x) measurableSet_Ioi
      (fun _ h => test_small hr (hx.trans h) (le_of_lt h) p)]
  unfold term splitFactor
  rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg h2.le (by finiteness)),
    lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg (h2.trans (hp.trans hq)).le
      (by finiteness)), left_integral hp hx, right_integral hq hx,
    restore_power hx p 2 _ (sub_pos.mpr hp), restore_power hx p q _ (sub_pos.mpr hq), add_mul]

/-- A two-term bound with different exponents for the two summands. -/
theorem test_le (hq : 2 ≤ q) (p t x y : ℝ) :
    test p q t x ≤ 2 ^ q * (term p 2 t y + term p q t (x-y)) := by
  have hscale (r z : ℝ) (hr : 0 ≤ r) (hrq : r ≤ q) (h : |x| ≤ 2 * |z|) :
      term p r t x ≤ 2 ^ q * term p r t z := by
    have he : ‖x‖ₑ ≤ 2 * ‖z‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
      simpa [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] using ENNReal.ofReal_le_ofReal h
    unfold term
    rw [mul_left_comm ((2:ℝ≥0∞)^q)]
    apply mul_le_mul_right
    refine (ENNReal.rpow_le_rpow he hr).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hrq) _
  rcases le_or_gt |x| (2 * |y|) with h|h
  · exact (min_le_left _ _).trans ((hscale 2 y (by norm_num) hq h).trans
      (mul_le_mul_right le_self_add _))
  · exact (min_le_right _ _).trans ((hscale q (x-y) (by linarith) le_rfl
      (by linarith [abs_sub_abs_le_abs_sub x y])).trans (mul_le_mul_right le_add_self _))

theorem test_meas (p q : ℝ) : Measurable (Function.uncurry (test p q)) := by
  unfold test term Function.uncurry
  fun_prop

theorem test_cost {S : Type*} [MeasurableSpace S] {μ : Measure S} [SFinite μ]
    {f : S → ℝ} (hp : 2 < p) (hq : p < q) (hf : AEMeasurable f μ) :
    (∫⁻ t in Ioi 0, ∫⁻ z, test p q t (f z) ∂μ) = splitFactor p q * cost μ p f := by
  have hm := (test_meas p q).comp (measurable_fst.prodMk (hf.measurable_mk.comp
    (measurable_snd (α := ℝ))))
  have he : ∀ t : ℝ, (∫⁻ z, test p q t (f z) ∂μ) = ∫⁻ z, test p q t (hf.mk f z) ∂μ :=
    fun t => lintegral_congr_ae (hf.ae_eq_mk.mono fun _ h => congrArg (test p q t) h)
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun t z => test p q t (hf.mk f z)) hm.aemeasurable,
    cost_congr hf.ae_eq_mk]
  simp_rw [test_integral hp hq]
  exact lintegral_const_mul' _ _ (splitFactor_fin p q)

theorem term_cost {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (p r t : ℝ) (f : S → ℝ) :
    (∫⁻ z, term p r t (f z) ∂μ) = ENNReal.ofReal (t ^ (p-r-1)) * cost μ r f :=
  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WavePLC.High
