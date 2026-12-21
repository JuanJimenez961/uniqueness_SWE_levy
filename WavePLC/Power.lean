module

public import WavePLC.Marks

@[expose] public section

/-!
# Power integrals

All estimates are in the extended nonnegative reals. In particular no moment
is set to zero by the convention for a nonintegrable real Bochner integral.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {p : ℝ} {f g : A → ℝ}
  {S : Set A}

def cost (μ : Measure A) (p : ℝ) (f : A → ℝ) := ∫⁻ x, ‖f x‖ₑ ^ p ∂μ

theorem cost_congr (h : f =ᵐ[μ] g) : cost μ p f = cost μ p g :=
  lintegral_congr_ae (h.mono fun _ hx => by dsimp only; rw [hx])

theorem cost_mono (hp : 0 < p) (h : ∀ x, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    cost μ p f ≤ cost μ p g :=
  lintegral_mono fun x => ENNReal.rpow_le_rpow (h x) hp.le

theorem cost_const (μ : Measure A) (p c : ℝ) :
    cost μ p (fun _ => c) = ‖c‖ₑ ^ p * μ univ :=
  lintegral_const _

theorem cost_smul (hp : 0 < p) (μ : Measure A) (c : ℝ) (f : A → ℝ) :
    cost μ p (fun x => c * f x) = ‖c‖ₑ ^ p * cost μ p f := by
  simp only [cost, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)

theorem cost_indicator (hp : 0 < p) (hs : MeasurableSet S) (f : A → ℝ) :
    cost μ p (S.indicator f) = cost (μ.restrict S) p f := by
  unfold cost
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S <;> simp [hx,ENNReal.zero_rpow_of_pos hp]

theorem cost_restrict_le (μ : Measure A) (p : ℝ) (f : A → ℝ) {S V : Set A}
    (h : S ⊆ V) : cost (μ.restrict S) p f ≤ cost (μ.restrict V) p f :=
  lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl

theorem cost_zero_iff (hp : 0 < p) (hf : Measurable f) :
    cost μ p f = 0 ↔ f =ᵐ[μ] 0 := by
  rw [cost,lintegral_eq_zero_iff (hf.eNorm.pow_const p)]
  simp only [EventuallyEq,Pi.zero_apply, ENNReal.rpow_eq_zero_iff_of_pos hp,eNorm_eq_zero]

theorem sum_power (hp : 0 < p) {x y z : ℝ≥0∞} (h : x ≤ y + z) :
    x ^ p ≤ 2 ^ p * (y ^ p + z ^ p) := by
  have h' : x ≤ 2 * max y z := by
    rw [two_mul]
    exact h.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow h' hp.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  apply mul_le_mul_right
  rcases le_total y z with h | h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

theorem cost_add_bound (hp : 0 < p) {k : A → ℝ} (hg : Measurable g)
    (h : ∀ x, ‖k x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ) :
    cost μ p k ≤ 2 ^ p * (cost μ p f + cost μ p g) := by
  unfold cost
  rw [← lintegral_add_right _ (hg.eNorm.pow_const p),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (by finiteness))]
  exact lintegral_mono fun x => sum_power hp (h x)

theorem cost_add (hp : 0 < p) (hg : Measurable g) :
    cost μ p (f + g) ≤ 2 ^ p * (cost μ p f + cost μ p g) :=
  cost_add_bound hp hg fun _ => eNorm_add_le _ _

theorem cost_sub (hp : 0 < p) (hg : Measurable g) :
    cost μ p (f - g) ≤ 2 ^ p * (cost μ p f + cost μ p g) :=
  cost_add_bound hp hg fun _ => eNorm_sub_le

theorem cost_rev (μ : Measure A) (p : ℝ) (f g : A → ℝ) :
    cost μ p (f - g) = cost μ p (g - f) := by
  exact lintegral_congr fun x => congrArg (fun a : ℝ≥0∞ => a ^ p) (eNorm_sub_rev (f x) (g x))

theorem cost_fatou {u : ℕ → A → ℝ} {B : ℝ≥0∞} (hu : ∀ n, Measurable (u n))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, cost μ p (u n) ≤ B) : cost μ p f ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => ‖u n x‖ₑ ^ p) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx using (hx.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ _ := (lintegral_liminf_le (f := fun n x => ‖u n x‖ₑ ^ p) (u := atTop)
      (fun n => (hu n).eNorm.pow_const p)).trans (liminf_le_of_frequently_le hb.frequently)

/-- Hölder's inequality on a finite window, with the case p = 1 included. -/
theorem integral_power_le (hp : 1 ≤ p) (hf : Measurable f) (hs : MeasurableSet S)
    (hsupp : ∀ x ∉ S, f x = 0) :
    ‖∫ x, f x ∂μ‖ₑ ^ p ≤ μ S ^ (p - 1) * cost μ p f := by
  have hp' := zero_lt_one.trans_le hp
  have he : S.indicator f = f := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
    exact (hsupp x hx).symm
  have h1 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := μ.restrict S)
    zero_lt_one hp hf.aestronglyMeasurable
  simp only [eLpNorm',ENNReal.rpow_one,div_one,Measure.restrict_apply_univ] at h1
  have h2 := ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm f).trans h1) hp'.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp'.ne', ENNReal.rpow_one,
    sub_mul,one_mul,one_div_mul_cancel hp'.ne',mul_comm] at h2
  rw [← integral_indicator hs,he] at h2
  rw [← show cost (μ.restrict S) p f = cost μ p f by rw [← cost_indicator hp' hs,he]]
  exact h2

end WavePLC
