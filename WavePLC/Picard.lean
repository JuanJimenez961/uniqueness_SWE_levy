module

public import WavePLC.Uniqueness

@[expose] public section

/-!
# Picard iteration

Start with the free wave. Every iterate uses the given noise, which may
itself be a truncation. The stopped estimates give integrability at each
step using just the local bounds on the deterministic input.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {a : Point d} {c : ℝ} {B : ℝ≥0∞} {X : ℕ → RF d Ω}

structure Picard (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (X : ℕ → RF d Ω) : Prop where
  start : X 0 = deterministic w
  pred : ∀ i, ξ.Predictable (X i)
  step : ∀ i, IsStep ξ K w T (σ ∘ X i) (X (i+1))

theorem convolution_exists (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hu : ξ.Predictable u) (hc : InCones ξ T p u) :
    ∃ Y : RF d Ω, ξ.Predictable Y ∧ InCones ξ T p Y ∧ IsStep ξ K w T u Y := by
  obtain ⟨Y,hY,hi⟩ := step_exists K hw hu (inputs_admissible h hb hu hc)
  exact ⟨Y,hY,(standard_estimates h hb).step_closed hw hu hi hc,hi⟩

theorem picard_exists (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ X, Picard ξ K w σ T X := by
  let A := {u : RF d Ω // ξ.Predictable u ∧ InCones ξ T p u}
  let _ := ξ.isProbability
  let z : A := ⟨deterministic w, ξ.deterministic_predictable hw.measurable,
    fun D _ _ => hw.bounded P h.pos _ D⟩
  have hs (u : A) : ∃ v : A, IsStep ξ K w T (σ ∘ u.val) v.val := by
    obtain ⟨Y,hY,hc,hi⟩ := convolution_exists h hb hw
      (u.property.1.comp hl.continuous.measurable) (u.property.2.lipschitz h.pos hl)
    exact ⟨⟨Y,hY,hc⟩,hi⟩
  choose f hf using hs
  let U : ℕ → A := Nat.rec z (fun _ x => f x)
  exact ⟨fun i => (U i).val,rfl,fun i => (U i).property.1,fun i => hf (U i)⟩

theorem Picard.inCones (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (j : ℕ) :
    InCones ξ T p (X j) := by
  induction j with
  | zero =>
    let _ := ξ.isProbability
    rw [hx.start]
    exact fun D _ _ => hw.bounded P he.pos _ D
  | succ j ih =>
    exact he.step_closed hw ((hx.pred j).comp hl.continuous.measurable)
      (hx.step j) (ih.lipschitz he.pos hl)

private theorem absorb (hp : 0 < p) (A : ℝ≥0∞) :
    let B := 2 * (2 ^ p * A)
    2 ^ p * (ratio p * B + A) = B := by
  dsimp
  rw [mul_add, ← mul_assoc, ratio_id hp, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness),one_mul,two_mul]

def Contracts (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ) (σ : ℝ → ℝ)
    (T p : ℝ) (D : Domain d) (τ : Clock Ω) (c : ℝ) :=
  ∀ {u v U V : RF d Ω} {A : ℝ≥0∞},
    ξ.Predictable u → ξ.Predictable v → IsStep ξ K w T (σ ∘ u) U →
    IsStep ξ K w T (σ ∘ v) V → Weighted P τ p T D c A (u-v) →
    Weighted P τ p T D c (ratio p * A) (U-V)

/-- A single geometric bound holds for all differences X_{j+k} − X_j. -/
theorem Picard.geometric (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (D : Domain d) (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ Contracts ξ K w σ T p D (tau ξ D T n) c ∧
      ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ j k : ℕ,
        Weighted P (tau ξ D T n) p T D c (ratio p ^ j * B) (X (j+k) - X j) := by
  obtain ⟨c,hc,hg⟩ := he.contraction hl D hn w
  obtain ⟨A,hA,h⟩ := ((hx.inCones he hw hl 1 D n hn).sub (hx.inCones he hw hl 0 D n hn)
    he.pos (hx.pred 0).measurable).weighted hc.le
  let B : ℝ≥0∞ := 2 * (2 ^ p * A)
  let τ := tau ξ D T n
  have hτ := tau_stopping ξ D T n
  have hb (k : ℕ) : Weighted P τ p T D c B (X k - X 0) := by
    induction k with
    | zero =>
      rw [sub_self]
      intro a _
      simp [stoppedCost,cost,atPoint,ENNReal.zero_rpow_of_pos he.pos]
    | succ k ih =>
      have hd := hg hτ le_rfl (hx.pred k) (hx.pred 0) (hx.step k) (hx.step 0) ih
      intro a ha
      let μ := P.restrict (before τ a.1)
      have hadd := cost_add (μ := μ) (f := atPoint (X (k+1)) a - atPoint (X 1) a)
        he.pos ((atPoint_meas (hx.pred 1).measurable a).sub (atPoint_meas (hx.pred 0).measurable a))
      rw [sub_add_sub_cancel] at hadd
      refine hadd.trans ((mul_le_mul_right (add_le_add (hd a ha) (h a ha)) _).trans ?_)
      rw [← add_mul, ← mul_assoc]
      exact le_of_eq (congrArg (· * weight c a.1) (absorb he.pos A))
  refine ⟨c,hc,fun hu hv => hg hτ le_rfl hu hv,B,ENNReal.mul_ne_top (by finiteness)
    (ENNReal.mul_ne_top (two_power_fin he.pos) hA),fun j k => ?_⟩
  induction j with
  | zero => simpa only [pow_zero,one_mul,zero_add] using hb k
  | succ j ih =>
    rw [Nat.succ_add, pow_succ',mul_assoc]
    exact hg hτ le_rfl (hx.pred (j+k)) (hx.pred j) (hx.step (j+k)) (hx.step j) ih

end WavePLC
