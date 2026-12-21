module

public import WavePLC.High.Scale

@[expose] public section

/-!
# Doubling a moment exponent

First apply the earlier exponent to the mixed term and to the square of
the integrand. The undetermined bound M is for all strict time restrictions.
It will be eliminated in the next step.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {K C M ε : ℝ≥0∞} {b : Scale ξ} {V : MarkField d Ω}

def Bound (b : Scale ξ) (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ {R V : MarkField d Ω}, ξ.RealPredictable R →
    (∫⁻ ω, ∫⁻ a, ‖R ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ →
    (∀ ω a, clockTime a ≤ 0 → R ω a = 0) →
    Measurable (Function.uncurry V) → b.Major R V →
    cost P p (ξ.centered R) ≤ C * b.charge p V

theorem bound_two (b : Scale ξ) : Bound b 2 1 := by
  intro R V hR hf _ hv hm
  rw [one_mul]
  exact (ξ.isometry hR hf).trans (lintegral_mono (hm.density hv))

private theorem add_cost {f g k : Ω → ℝ} (hp : 0 < p) (hg : AEMeasurable g P)
    (h : ∀ᵐ ω ∂P, ‖k ω‖ₑ ≤ ‖f ω‖ₑ + ‖g ω‖ₑ) :
    cost P p k ≤ 2 ^ p * (cost P p f + cost P p g) := by
  unfold cost
  rw [← lintegral_add_right' _ (hg.eNorm.pow_const p),
    ← lintegral_const_mul' _ _ (two_power_fin hp)]
  apply lintegral_mono_ae
  filter_upwards [h] with ω hω using sum_power hp hω

private theorem square_cost {X Y Z D : Ω → ℝ} (hp : 0 < p)
    (hz : AEMeasurable Z P) (hd : Measurable D)
    (h : ∀ᵐ ω ∂P, X ω ^ 2 ≤ 2 * Y ω + (Z ω + D ω)) :
    cost P (2*p) X ≤ (2 ^ p * 2 ^ p) * (cost P p Y + (cost P p Z + cost P p D)) := by
  have he : cost P (2*p) X = cost P p (fun ω => X ω ^ 2) := by
    simp only [cost,ENNReal.rpow_mul,ENNReal.rpow_two,eNorm_pow]
  have ht : ∀ᵐ ω ∂P, ‖X ω ^ 2‖ₑ ≤ ‖2 * Y ω‖ₑ + ‖(Z+D) ω‖ₑ := by
    filter_upwards [h] with ω hω
    apply le_trans _ (eNorm_add_le (2 * Y ω) ((Z+D) ω))
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hω.trans (le_abs_self _))
  rw [he,mul_assoc,mul_add ((2:ℝ≥0∞) ^ p) (cost P p Y)]
  refine (add_cost hp (hz.add hd.aemeasurable) ht).trans ?_
  rw [cost_smul hp,show ‖(2:ℝ)‖ₑ = 2 by norm_num [Real.eNorm_eq_ofReal_abs]]
  exact mul_le_mul_right (add_le_add le_rfl (cost_add hp hd)) _

theorem Test.pos_time (hw : Window ξ W) (h : Test W K R) :
    ∀ ω a, clockTime a ≤ 0 → R ω a = 0 :=
  fun ω a ha => h.support ω a fun ha' => ha.not_gt (hw.pos a ha')

def factor (p : ℝ) : ℝ≥0∞ := 2 ^ p * 2 ^ p

def remainder (b : Scale ξ) (p : ℝ) (C : ℝ≥0∞) :=
  C * ‖b.cap‖ₑ ^ p + b.μ univ ^ (p - 1)

theorem auxiliary_bound (hq : 1 ≤ q) (ih : Bound b q C)
    (hw : Window ξ W) (hR : ξ.RealPredictable R) (h : Test W K R) (hk : K ≠ ∞)
    (hv : Measurable (Function.uncurry V)) (hm : b.Major R V)
    (hs : ∀ t, cost P (2*q) (ξ.centered (prior R t)) ≤ M)
    (he : ε ≠ 0) (hf : ε ≠ ∞) :
    cost P (2*q) (ξ.centered R) ≤ factor q *
      (C * (ε * (b.μ univ * M) + ε⁻¹ * b.charge (2*q) V) +
        remainder b q C * b.charge (2*q) V) := by
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨J,hJ,hj⟩ := prior_version hw hR h hk
  have hjs (a) : cost P (2*q) (atPoint J a) ≤ M := by
    refine le_trans (le_of_eq (cost_congr ?_)) (hs a.1)
    filter_upwards [hj] with ω hω using hω a
  have hx := ih (mixed_pred hR hJ) (mixed_first hR hw h hk hj)
    (fun ω a ha => by rw [mixed,h.pos_time hw ω a ha,zero_mul])
    (Scale.mixed_meas hv hJ) (hm.mixed J)
  have h1 := hx.trans (mul_le_mul_right (b.charge_mixed hv hJ hq' hjs he hf) C)
  have h2f := h.square.first hw (ENNReal.pow_ne_top hk)
  have h2m : Measurable (Function.uncurry (fun ω a => b.cap * V ω a ^ 2)) :=
    measurable_const.mul (hv.pow_const (2:ℕ))
  have h2 := ih (squared_pred hR) h2f (h.square.pos_time hw) h2m hm.square
  rw [Scale.charge_square b hq',← mul_assoc] at h2
  have hz := ξ.centered_aemeasurable (squared_pred hR) h2f
  have hd : Measurable (fun ω => ∫ a, squared R ω a ∂ξ.intensity) :=
    (squared_pred hR).measurable.stronglyMeasurable.integral_prod_right'.measurable
  refine (square_cost hq' hz hd (square_bound hw hR h hk hj)).trans ?_
  rw [remainder,add_mul]
  exact mul_le_mul_right (add_le_add h1 (add_le_add h2 (hm.drift hv hq))) _

end WavePLC.High
