module

public import WavePLC.High.Absorb

@[expose] public section

/-!
# Moment bounds for compensated sums at powers of two

Truncation of the integrand and the support is temporary. Absolute
integrability at order one identifies the two pathwise limits. Fatou's
lemma keeps the constant independent of the two truncations.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

private def block (ξ : Noise d P) (n : ℕ) :=
  spanningSets ξ.intensity n ∩ {a | clockTime a ∈ Ioc 0 (n:ℝ)}

private theorem block_window (ξ : Noise d P) (n : ℕ) : Window ξ (block ξ n) :=
  ⟨(measurableSet_spanningSets _ _).inter (measurableSet_Ioc.preimage (measurable_clockTime d)),
    fun _ h => h.2.1,⟨n,fun _ h => h.2.2⟩,ne_top_of_le_ne_top
      (measure_spanningSets_lt_top ξ.intensity n).ne (measure_mono inter_subset_left)⟩

private def approx (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) :=
  mask (fun ω a => cut n (R ω a)) (block ξ n)

private theorem approx_test (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) :
    Test (block ξ n) (ENNReal.ofReal n) (approx ξ R n) := by
  constructor
  · intro ω a
    by_cases h : a ∈ block ξ n
    · rw [approx,mask,indicator_of_mem h,Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (cut_le _ _)
    · simp [approx,mask,h]
  · intro ω a h
    simp [approx,mask,h]

private theorem approx_pred (hR : ξ.RealPredictable R) (n : ℕ) :
    ξ.RealPredictable (approx ξ R n) :=
  mask_predictable (hR.realtest (measurable_cut n)) (block_window ξ n).meas

private theorem approx_eq (ξ : Noise d P) (R : MarkField d Ω) (n : ℕ) (ω : Ω) (a : Mark d) :
    approx ξ R n ω a = 0 ∨ approx ξ R n ω a = R ω a := by
  by_cases h : a ∈ block ξ n
  · by_cases hc : |R ω a| ≤ n <;> simp [approx,mask,h,cut,hc]
  · simp [approx,mask,h]

private theorem approx_eventual (ξ : Noise d P)
    (hp : ∀ ω a, clockTime a ≤ 0 → R ω a = 0) (ω : Ω) (a : Mark d) :
    ∀ᶠ n : ℕ in atTop, approx ξ R n ω a = R ω a := by
  by_cases ht : 0 < clockTime a
  · obtain ⟨j,hj⟩ := mem_iUnion.mp (show a ∈ ⋃ n, spanningSets ξ.intensity n by
      rw [iUnion_spanningSets]; exact mem_univ _)
    filter_upwards [eventually_ge_atTop j,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (clockTime a)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |R ω a|)] with n hn hu hv
    have ha : a ∈ block ξ n := ⟨monotone_spanningSets ξ.intensity hn hj,ht,hu⟩
    simp [approx,mask,cut,ha,hv]
  · exact Eventually.of_forall fun n => (approx_eq ξ R n ω a).elim
      (fun h => h.trans (hp ω a (not_lt.mp ht)).symm) id

private theorem approx_limit (hR : ξ.RealPredictable R)
    (hp : ∀ ω a, clockTime a ≤ 0 → R ω a = 0) {ω : Ω} {μ : Measure (Mark d)}
    (h : Integrable (R ω) μ) :
    Tendsto (fun n => ∫ a, approx ξ R n ω a ∂μ) atTop (𝓝 (∫ a, R ω a ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun a => ‖R ω a‖)
    (fun n => ((approx_pred hR n).path ω).aestronglyMeasurable) h.norm
    (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · rcases approx_eq ξ R n ω a with hz | hz <;> simp [hz]
  · exact tendsto_const_nhds.congr' ((approx_eventual ξ hp ω a).mono fun _ h => h.symm)

theorem fatou_ae {μ : Measure Ω} {u : ℕ → Ω → ℝ} {f : Ω → ℝ} {B : ℝ≥0∞}
    (hu : ∀ n, AEMeasurable (u n) μ)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (f ω)))
    (hb : ∀ n, cost μ p (u n) ≤ B) : cost μ p f ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun n => ‖u n x‖ₑ ^ p) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx using (hx.eNorm.ennrpow_const p).liminf_eq.symm
    _ ≤ _ := (lintegral_liminf_le' (f := fun n x => ‖u n x‖ₑ ^ p) (u := atTop)
      (fun n => (hu n).eNorm.pow_const p)).trans (liminf_le_of_frequently_le
        (Eventually.of_forall hb).frequently)

theorem uniform_double (b : Scale ξ) {C : ℝ≥0∞} (hq : 1 ≤ q) (hc : C ≠ ∞) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ b' : Scale ξ,
      b'.cap = b.cap → b'.μ univ = b.μ univ → Bound b' q C → Bound b' (2*q) L := by
  obtain ⟨L,hl,ht⟩ := uniform_tests b hq hc
  refine ⟨L,hl,?_⟩
  intro b' hc' hv' ih R V hR hf hp hv hm
  have ha (n) := approx_test ξ R n
  have hu (n) := ξ.centered_aemeasurable (approx_pred hR n)
    ((ha n).first (block_window ξ n) ENNReal.ofReal_ne_top)
  refine fatou_ae hu ?_ (fun n => ht b' hc' hv' ih (block_window ξ n) (approx_pred hR n)
    (ha n) ENNReal.ofReal_ne_top hv ?_)
  · filter_upwards [hR.integrable_sample hf,hR.integrable_path hf] with ω hN hμ
    exact (approx_limit hR hp hN).sub (approx_limit hR hp hμ)
  · intro ω a
    rcases approx_eq ξ R n ω a with h | h
    · simp [h]
    · rw [h]
      exact hm ω a

theorem double {b : Scale ξ} {C : ℝ≥0∞} (hq : 1 ≤ q) (ih : Bound b q C) (hc : C ≠ ∞) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Bound b (2*q) L := by
  obtain ⟨L,hl,h⟩ := uniform_double b hq hc
  exact ⟨L,hl,h b rfl rfl ih⟩

def power (k : ℕ) := (2:ℝ) ^ (k+1)

theorem power_ge (k : ℕ) : 2 ≤ power k := by
  rw [power,pow_succ]
  exact le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))

theorem uniform_dyadic (b : Scale ξ) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ b' : Scale ξ,
      b'.cap = b.cap → b'.μ univ = b.μ univ → Bound b' (power k) C := by
  induction k with
  | zero =>
    rw [show power 0 = 2 by norm_num [power]]
    exact ⟨1,ENNReal.one_ne_top,fun b' _ _ => bound_two b'⟩
  | succ k ih =>
    obtain ⟨C,hc,ih⟩ := ih
    obtain ⟨L,hl,h⟩ := uniform_double b (le_trans (by norm_num) (power_ge k)) hc
    rw [show power (k+1) = 2 * power k by rw [power,pow_succ,mul_comm]; rfl]
    exact ⟨L,hl,fun b' ha hm => h b' ha hm (ih b' ha hm)⟩

theorem dyadic (b : Scale ξ) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ Bound b (power k) C := by
  obtain ⟨C,hc,h⟩ := uniform_dyadic b k
  exact ⟨C,hc,h b rfl rfl⟩

end WavePLC.High
