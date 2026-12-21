module

public import WavePLC.Kernel

@[expose] public section

/-!
# The time weight

Exponential weights sum the same Volterra iteration as the ordered time
simplex bound. On a fixed time interval the weight is bounded above and
below. No moment in space outside the cone is used.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {p c t T : ℝ} {K : WaveKernel d}

def weight (c t : ℝ) := ENNReal.ofReal (Real.exp (c * t))

theorem weight_fin (c t : ℝ) : weight c t ≠ ∞ := ENNReal.ofReal_ne_top

theorem weight_one (hc : 0 ≤ c) (ht : 0 ≤ t) : 1 ≤ weight c t :=
  ENNReal.one_le_ofReal.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hc ht))

theorem weight_mono (hc : 0 ≤ c) : Monotone (weight c) :=
  fun _ _ h => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hc))

theorem weight_integral (hc : 0 < c) (ht : 0 ≤ t) :
    (∫⁻ s in Ioo 0 t, weight c s) ≤ (ENNReal.ofReal c)⁻¹ * weight c t := by
  have hf : IntegrableOn (fun s => Real.exp (c*s)) (Ioo 0 t) := by
    exact (by fun_prop : Continuous (fun s => Real.exp (c*s))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  unfold weight
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_mul_left Real.exp hc.ne',
    integral_exp, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_pos _).le)) _

/-- Integrating a time-dependent bound for the input over all earlier points.
The same slice constant works for the exponential and simplex estimates. -/
theorem kernel_time_bound (hp : 0 < p) (hb : K.SliceBound p T) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → (∀ t, φ t ≠ ∞) →
      ∀ a : Point d, a.1 ∈ Icc 0 T →
        (∫⁻ y, ‖K.val a y‖ₑ ^ p * φ y.1 ∂base d) ≤ A * ∫⁻ s in Ioo 0 a.1, φ s := by
  obtain ⟨A,hA,hb⟩ := hb
  refine ⟨A,hA,fun φ hφ hfφ a ha => ?_⟩
  let f := fun y => ‖K.val a y‖ₑ ^ p * φ y.1
  have hf : Measurable f :=
    ((K.meas a).eNorm.pow_const p).mul (hφ.comp measurable_fst)
  have hs (s : ℝ) : (∫⁻ y, f (s,y)) ≤
      (Ioo 0 a.1).indicator (fun u => A * φ u) s := by
    by_cases h : s ∈ Ioo 0 a.1
    · rw [indicator_of_mem h]
      unfold f
      rw [lintegral_mul_const' _ _ (hfφ _)]
      exact mul_le_mul_left (hb a ha s h) _
    · have hz (y : Space d) : K.val a (s,y) = 0 := by
        by_contra hn
        have he := K.causal _ _ hn
        exact h ⟨he.1,he.lt⟩
      simp only [f,hz,eNorm_zero, ENNReal.zero_rpow_of_pos hp,zero_mul,lintegral_zero,zero_le]
  change (∫⁻ y, f y ∂base d) ≤ _
  rw [base,lintegral_prod f hf.aemeasurable]
  refine (lintegral_mono hs).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, lintegral_const_mul' _ _ hA]

/-- Kernel estimate on the entire past, uniform in the output point. -/
theorem kernel_weight (hp : 0 < p) (hb : K.SliceBound p T) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ c : ℝ, 0 < c → ∀ a : Point d, a.1 ∈ Icc 0 T →
      (∫⁻ y, ‖K.val a y‖ₑ ^ p * weight c y.1 ∂base d) ≤
        A * (ENNReal.ofReal c)⁻¹ * weight c a.1 := by
  obtain ⟨A,hA,hk⟩ := kernel_time_bound hp hb
  refine ⟨A,hA,fun c hc a ha => ?_⟩
  refine (hk (weight c) (by unfold weight; fun_prop) (weight_fin c) a ha).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (weight_integral hc ha.1) _

def ratio (p : ℝ) : ℝ≥0∞ := ((2:ℝ≥0∞) ^ p)⁻¹ * 2⁻¹

theorem two_power_fin (hp : 0 < p) : (2:ℝ≥0∞) ^ p ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg hp.le (by finiteness)

theorem ratio_id (hp : 0 < p) : (2:ℝ≥0∞) ^ p * ratio p = 2⁻¹ := by
  rw [ratio, ← mul_assoc,ENNReal.mul_inv_cancel
    (ENNReal.rpow_pos_of_nonneg (by norm_num) hp.le).ne' (two_power_fin hp),one_mul]

theorem ratio_lt (hp : 0 < p) : ratio p < 1 := by
  calc
    _ ≤ (2:ℝ≥0∞) ^ p * ratio p := le_mul_of_one_le_left' (ENNReal.one_le_rpow (by norm_num) hp)
    _ < 1 := by rw [ratio_id hp]; simp

theorem ratio_zero (hp : 0 < p) :
    Tendsto (fun n : ℕ => ratio p ^ n) atTop (𝓝 0) :=
  ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_lt hp)

/-- Choose c after the cutoff, domain and Lipschitz constant have been fixed. -/
theorem choose_rate (hp : 0 < p) {B : ℝ≥0∞} (hB : B ≠ ∞) :
    ∃ c : ℝ, 0 < c ∧ B * (ENNReal.ofReal c)⁻¹ ≤ ratio p := by
  have hr : ratio p ≠ 0 := by
    intro h
    have he := ratio_id hp
    rw [h, mul_zero] at he
    exact (show (2:ℝ≥0∞)⁻¹ ≠ 0 by simp) he.symm
  let C := B / ratio p + 1
  have hc : C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.div_ne_top hB hr,ENNReal.one_ne_top⟩
  have hc' : C ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  refine ⟨C.toReal,ENNReal.toReal_pos hc' hc,?_⟩
  rw [ENNReal.ofReal_toReal hc,← div_eq_mul_inv,(ENNReal.div_le_iff hc' hc),
    mul_comm,← ENNReal.div_le_iff hr (ratio_lt hp).ne_top]
  exact le_self_add

end WavePLC
