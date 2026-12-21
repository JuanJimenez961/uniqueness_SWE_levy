module

public import WavePLC.High.Step

@[expose] public section

/-!
# A bound independent of the auxiliary finite window

The preliminary bound is used exactly once. The supremum that is cancelled
from both sides is finite. The final constant depends only on the exponent,
the weight and the earlier moment bound.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {K C M ε : ℝ≥0∞} {b : Scale ξ} {V : MarkField d Ω}

private theorem choose_small {A : ℝ≥0∞} (ha : A ≠ ∞) :
    ∃ ε : ℝ≥0∞, ε ≠ 0 ∧ ε ≠ ∞ ∧ A * ε ≤ 2⁻¹ := by
  have hz : A+1 ≠ 0 := (lt_of_lt_of_le zero_lt_one le_add_self).ne'
  have hf := ENNReal.add_ne_top.mpr ⟨ha,ENNReal.one_ne_top⟩
  refine ⟨(A+1)⁻¹ * 2⁻¹, mul_ne_zero (ENNReal.inv_ne_zero.mpr hf) (by simp),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hz) (by simp), ?_⟩
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_left (mul_le_mul_left (show A ≤ A+1 from le_self_add) (A+1)⁻¹) _) ?_
  rw [ENNReal.mul_inv_cancel hz hf,one_mul]

private theorem absorb {F C A B M Q ε : ℝ≥0∞} (hm : M ≠ ∞)
    (he : F * C * A * ε ≤ 2⁻¹)
    (h : M ≤ F * (C * (ε * (A * M) + ε⁻¹ * Q) + B * Q)) :
    M ≤ 2 * (F * (C * ε⁻¹ + B)) * Q := by
  let L := F * (C * ε⁻¹ + B) * Q
  have hh : M ≤ M/2 + L := calc
    M ≤ _ := h
    _ = F * C * A * ε * M + L := by unfold L; ring
    _ ≤ 2⁻¹ * M + L := add_le_add (mul_le_mul_left he _) le_rfl
    _ = M/2 + L := by rw [div_eq_mul_inv,mul_comm M]
  have hhalf : M/2 ≤ L := by
    apply ENNReal.le_of_add_le_add_left (ENNReal.div_ne_top hm (by norm_num : (2:ℝ≥0∞) ≠ 0))
    rw [ENNReal.add_halves]
    exact hh
  rw [mul_assoc,two_mul]
  exact hh.trans (add_le_add hhalf le_rfl)

def supremum (ξ : Noise d P) (p : ℝ) (R : MarkField d Ω) :=
  ⨆ t : ℝ, cost P p (ξ.centered (prior R t))

theorem supremum_fin (hw : Window ξ W) (h : Test W K R) (hk : K ≠ ∞) (hp : 0 < p) :
    supremum ξ p R ≠ ∞ := by
  refine ne_top_of_le_ne_top (crude_fin hw hk hp) (iSup_le fun t => ?_)
  exact lintegral_mono fun ω => ENNReal.rpow_le_rpow
    ((h.masked {a | clockTime a < t}).crude_bound hw ω) hp.le

theorem le_supremum (hw : Window ξ W) (h : Test W K R) (p : ℝ) :
    cost P p (ξ.centered R) ≤ supremum ξ p R := by
  obtain ⟨T,hT⟩ := hw.upper
  have he : prior R (T+1) = R := by
    funext ω a
    by_cases ht : clockTime a < T+1
    · simp [prior,mask,ht]
    · have hout : a ∉ W := fun ha => ht ((hT _ ha).trans_lt (lt_add_one T))
      simp [prior,mask,ht,h.support ω _ hout]
  exact le_iSup_of_le (T+1) (by rw [he])

/-- Only the cap and the total mass of the weight enter the constant. -/
theorem uniform_tests (b : Scale ξ) (hq : 1 ≤ q) (hc : C ≠ ∞) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∀ b' : Scale ξ,
    b'.cap = b.cap → b'.μ univ = b.μ univ → Bound b' q C →
    ∀ {W : Set (Mark d)} {K : ℝ≥0∞} {R V : MarkField d Ω},
    Window ξ W → ξ.RealPredictable R → Test W K R → K ≠ ∞ →
    Measurable (Function.uncurry V) → b'.Major R V →
    cost P (2*q) (ξ.centered R) ≤ L * b'.charge (2*q) V := by
  have hq' := zero_lt_one.trans_le hq
  have hf : factor q ≠ ∞ := ENNReal.mul_ne_top (two_power_fin hq') (two_power_fin hq')
  have hb : remainder b q C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc (ENNReal.rpow_ne_top_of_nonneg hq'.le eNorm_ne_top),
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (measure_ne_top _ _)⟩
  obtain ⟨ε,he,he',hle⟩ := choose_small
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hf hc) (measure_ne_top b.μ univ))
  refine ⟨2 * (factor q * (C * ε⁻¹ + remainder b q C)),
    ENNReal.mul_ne_top (by finiteness) (ENNReal.mul_ne_top hf
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hc (ENNReal.inv_ne_top.mpr he),hb⟩)),?_⟩
  intro b' hcap hmass ih W K R V hw hR h hk hv hm
  have hr : remainder b' q C = remainder b q C := by rw [remainder,remainder,hcap,hmass]
  rw [← hr]
  rw [← hmass] at hle
  refine (le_supremum hw h _).trans (absorb (supremum_fin hw h hk (by positivity)) hle ?_)
  refine iSup_le fun t => auxiliary_bound hq ih hw (prior_pred hR t)
    (h.masked _) hk hv (hm.prior t) (fun s => ?_) he he'
  rw [prior_prior]
  exact le_iSup (fun u => cost P (2*q) (ξ.centered (prior R u))) (min s t)

theorem bound_on_tests (hq : 1 ≤ q) (ih : Bound b q C) (hc : C ≠ ∞) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
    ∀ {W : Set (Mark d)} {K : ℝ≥0∞} {R V : MarkField d Ω},
    Window ξ W → ξ.RealPredictable R → Test W K R → K ≠ ∞ →
    Measurable (Function.uncurry V) → b.Major R V →
    cost P (2*q) (ξ.centered R) ≤ L * b.charge (2*q) V := by
  obtain ⟨L,hl,h⟩ := uniform_tests b hq hc
  exact ⟨L,hl,h b rfl rfl ih⟩

end WavePLC.High
