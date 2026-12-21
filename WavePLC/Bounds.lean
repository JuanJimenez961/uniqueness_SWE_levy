module

public import WavePLC.Equation

@[expose] public section

/-!
# Stopped bounds on a cone

We keep the clock fixed in comparisons. It can be smaller than the first
large jump, including a minimum with another stopping time.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v H G : RF d Ω}
  {L : ℝ≥0} {a : Point d} {c : ℝ} {B : ℝ≥0∞} {S : Set (Point d)}

def Weighted (P : Measure Ω) (τ : Clock Ω) (p T : ℝ) (D : Domain d)
    (c : ℝ) (B : ℝ≥0∞) (u : RF d Ω) :=
  ∀ a ∈ D.cone T, stoppedCost P τ p u a ≤ B * weight c a.1

theorem BoundedOn.weighted (h : BoundedOn P τ p (D.cone T) u) (hc : 0 ≤ c) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ Weighted P τ p T D c B u := by
  obtain ⟨B,hB,hu⟩ := h
  exact ⟨B,hB, fun a ha => (hu a ha).trans (le_mul_of_one_le_right'
    (weight_one hc ha.1.1))⟩

theorem Weighted.bounded (h : Weighted P τ p T D c B u) (hB : B ≠ ∞) (hc : 0 ≤ c) :
    BoundedOn P τ p (D.cone T) u :=
  ⟨B * weight c T,ENNReal.mul_ne_top hB (weight_fin _ _), fun a ha =>
    (h a ha).trans (mul_le_mul_right (weight_mono hc ha.1.2) B)⟩

theorem Weighted.weaken {A : ℝ≥0∞} (h : Weighted P τ p T D c A u) (hb : A ≤ B) :
    Weighted P τ p T D c B u :=
  fun a ha => (h a ha).trans (mul_le_mul_left hb _)

theorem stoppedCost_sub (hp : 0 < p) (hv : Measurable v) (P : Measure Ω)
    (τ : Clock Ω) (a : Point d) (u : RF d Ω) :
    stoppedCost P τ p (u-v) a ≤ 2 ^ p *
      (stoppedCost P τ p u a + stoppedCost P τ p v a) :=
  cost_sub (f := atPoint u a) hp (atPoint_meas hv a)

theorem BoundedOn.sub (h : BoundedOn P τ p S u) (g : BoundedOn P τ p S v)
    (hp : 0 < p) (hv : Measurable v) : BoundedOn P τ p S (u-v) := by
  obtain ⟨A,hA,hu⟩ := h
  obtain ⟨B,hB,hv'⟩ := g
  exact ⟨_, ENNReal.mul_ne_top (two_power_fin hp) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),
    fun a ha => (stoppedCost_sub hp hv P τ a u).trans
      (mul_le_mul_right (add_le_add (hu a ha) (hv' a ha)) _)⟩

theorem BoundedOn.add (h : BoundedOn P τ p S u) (g : BoundedOn P τ p S v)
    (hp : 0 < p) (hv : Measurable v) : BoundedOn P τ p S (u+v) := by
  obtain ⟨A,hA,hu⟩ := h
  obtain ⟨B,hB,hv'⟩ := g
  refine ⟨_, ENNReal.mul_ne_top (two_power_fin hp) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),
    fun a ha => ?_⟩
  exact (cost_add (f := atPoint u a) hp (atPoint_meas hv a)).trans
    (mul_le_mul_right (add_le_add (hu a ha) (hv' a ha)) _)

theorem constant_cost (P : Measure Ω) [IsProbabilityMeasure P] (p x : ℝ) (E : Set Ω) :
    cost (P.restrict E) p (fun _ => x) ≤ ‖x‖ₑ ^ p := by
  rw [cost_const, Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' prob_le_one

theorem FreeWave.bounded (hw : FreeWave T w) (P : Measure Ω) [IsProbabilityMeasure P]
    (hp : 0 < p) (τ : Clock Ω) (D : Domain d) :
    BoundedOn P τ p (D.cone T) (deterministic w) := by
  obtain ⟨R,hR,hb⟩ := (D.footprint_bounded T).exists_pos_norm_le
  obtain ⟨M,hM⟩ := hw.localBound R hR
  refine ⟨_, ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.ofReal_ne_top (r := M)),
    fun a ha => (constant_cost P p (w a) _).trans (ENNReal.rpow_le_rpow ?_ hp.le)⟩
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hM a ha.1 (hb _ (D.in_footprint ha)))

theorem lipschitz_cost (hp : 0 < p) (hl : LipschitzWith L σ)
    (P : Measure Ω) (f g : Ω → ℝ) :
    cost P p (σ ∘ f - σ ∘ g) ≤ (L : ℝ≥0∞) ^ p * cost P p (f-g) := by
  unfold cost
  rw [← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg hp.le (show (L:ℝ≥0∞) ≠ ∞ by finiteness))]
  apply lintegral_mono
  intro ω
  have he := hl.edist_le_mul (f ω) (g ω)
  rw [eDist_eq_eNorm_sub,eDist_eq_eNorm_sub] at he
  dsimp only
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow he hp.le

theorem BoundedOn.lipschitz [IsProbabilityMeasure P] (h : BoundedOn P τ p S u)
    (hp : 0 < p) (hl : LipschitzWith L σ) : BoundedOn P τ p S (σ ∘ u) := by
  obtain ⟨A,hA,hu⟩ := h
  let v : RF d Ω := fun _ => σ 0
  have hv : BoundedOn P τ p S v :=
    ⟨_,ENNReal.rpow_ne_top_of_nonneg hp.le (eNorm_ne_top (x := σ 0)),
      fun a _ => constant_cost P p _ _⟩
  have hd : BoundedOn P τ p S (σ ∘ u - v) := by
    refine ⟨_,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le
      (show (L:ℝ≥0∞) ≠ ∞ by finiteness)) hA, fun a ha => ?_⟩
    have hx := lipschitz_cost hp hl (P.restrict (before τ a.1)) (atPoint u a) 0
    rw [sub_zero] at hx
    exact hx.trans (mul_le_mul_right (hu a ha) _)
  simpa only [sub_add_cancel] using hd.add hv hp measurable_const

theorem BoundedOn.restrict (h : BoundedOn P τ p S u) (hp : 0 < p) (E : Set (Point d × Ω)) :
    BoundedOn P τ p S (E.indicator u) := by
  obtain ⟨A,hA,hu⟩ := h
  refine ⟨A,hA, fun a ha => le_trans (cost_mono hp ?_) (hu a ha)⟩
  intro ω
  rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs]
  exact Noise.abs_indicator_le E u (a,ω)

theorem inCones_zero (ξ : Noise d P) (hp : 0 < p) (T : ℝ) :
    InCones ξ T p (0 : RF d Ω) := by
  intro D n _
  refine ⟨0,ENNReal.zero_ne_top,fun a _ => ?_⟩
  simp [stoppedCost,cost,atPoint,ENNReal.zero_rpow_of_pos hp]

theorem InCones.lipschitz (h : InCones ξ T p u) (hp : 0 < p) (hl : LipschitzWith L σ) :
    InCones ξ T p (σ ∘ u) := by
  let _ := ξ.isProbability
  exact fun D n hn => (h D n hn).lipschitz hp hl

theorem InCones.restrict (h : InCones ξ T p u) (hp : 0 < p) (E : Set (Point d × Ω)) :
    InCones ξ T p (E.indicator u) :=
  fun D n hn => (h D n hn).restrict hp E

theorem Weighted.lipschitz (h : Weighted P τ p T D c B (u-v))
    (hp : 0 < p) (hl : LipschitzWith L σ) :
    Weighted P τ p T D c ((L : ℝ≥0∞) ^ p * B) (σ ∘ u - σ ∘ v) := by
  intro a ha
  rw [mul_assoc]
  exact (lipschitz_cost hp hl _ (atPoint u a) (atPoint v a)).trans
    (mul_le_mul_right (h a ha) _)

end WavePLC
