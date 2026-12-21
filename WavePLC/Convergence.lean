module

public import WavePLC.Picard

@[expose] public section

/-!
# Convergence at each deterministic point

The dyadic factor in the contraction gives summable probabilities for large
successive differences. This proves almost sure convergence on each stopped
event. Fatou's lemma then gives the stopped moment estimate for the limit.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {a : Point d} {c : ℝ} {B : ℝ≥0∞} {X : ℕ → RF d Ω}

/-- Only a positive power is used in the Borel–Cantelli argument. -/
theorem geometric_cauchy {Y : ℕ → Ω → ℝ} (hp : 0 < p)
    (hy : ∀ n, Measurable (Y n)) (hB : B ≠ ∞)
    (hb : ∀ n : ℕ, cost P p (Y (n+1) - Y n) ≤ ratio p ^ n * B) :
    ∀ᵐ ω ∂P, CauchySeq (fun n => Y n ω) := by
  let Z := fun n : ℕ => fun ω => (2:ℝ)^n * (Y (n+1) ω - Y n ω)
  have hz (n : ℕ) : cost P p (Z n) ≤ (2⁻¹:ℝ≥0∞) ^ n * B := by
    change cost P p (fun ω => (2:ℝ)^n * (Y (n+1) - Y n) ω) ≤ _
    rw [cost_smul hp,Real.eNorm_eq_ofReal_abs,abs_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
      ← ENNReal.rpow_natCast_mul, mul_comm (n:ℝ), ENNReal.rpow_mul_natCast]
    refine (mul_le_mul_right (hb n) _).trans ?_
    rw [← mul_assoc,← mul_pow,ratio_id hp]
  let S (n : ℕ) := {ω | 1 ≤ ‖Z n ω‖ₑ ^ p}
  have hs (n : ℕ) : P (S n) ≤ (2⁻¹:ℝ≥0∞) ^ n * B := by
    have hm : Measurable (Z n) :=
      measurable_const.mul ((hy (n+1)).sub (hy n))
    exact (one_mul (P (S n))).ge.trans
      ((mul_meas_ge_le_lintegral (hm.eNorm.pow_const p) 1).trans (hz n))
  have hf : ∑' n, P (S n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hs)
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two,inv_inv]
    exact ENNReal.mul_ne_top (by finiteness) hB
  filter_upwards [ae_eventually_notMem hf] with ω hω
  apply cauchySeq_of_summable_dist
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)) ?_
  filter_upwards [hω] with n hn
  have h1 : ‖Z n ω‖ₑ < 1 :=
    lt_of_not_ge (fun h => hn (ENNReal.one_le_rpow h hp))
  have h2 := ENNReal.ofReal_le_one.mp (by rw [← Real.eNorm_eq_ofReal_abs]; exact h1.le :
    ENNReal.ofReal |Z n ω| ≤ 1)
  simp only [Z,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at h2
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg,Real.dist_eq,abs_sub_comm,inv_pow,
    ← one_div,le_div_iff₀ (by positivity),mul_comm]
  exact h2

theorem Picard.converges_on (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (ha : a ∈ D.cone T) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P.restrict (before (tau ξ D T n) a.1),
      Tendsto (fun j => X j (a,ω)) atTop (𝓝 (pointLimit X (a,ω))) := by
  obtain ⟨c,_,_,B,hB,h⟩ := hx.geometric he hw hl D hn
  have hc := geometric_cauchy (P := P.restrict (before (tau ξ D T n) a.1))
    (Y := fun j => atPoint (X j) a) he.pos (fun j => atPoint_meas (hx.pred j).measurable a)
    (ENNReal.mul_ne_top hB (weight_fin c a.1)) (fun j => by
      rw [← mul_assoc]; exact h j 1 a ha)
  filter_upwards [hc] with ω hω
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hω
  rw [show pointLimit X (a,ω) = x from hx.liminf_eq]
  exact hx

theorem Picard.converges (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (ha : a.1 ∈ Icc 0 T) :
    ∀ᵐ ω ∂P, Tendsto (fun j => X j (a,ω)) atTop (𝓝 (pointLimit X (a,ω))) := by
  let D := Domain.singleton a.2
  have hf : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → ω ∈ before (tau ξ D T n) a.1 →
      Tendsto (fun j => X j (a,ω)) atTop (𝓝 (pointLimit X (a,ω))) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 1 ≤ n
    · exact ((ae_restrict_iff' (before_meas (tau_stopping ξ D T n) _)).mp
        (hx.converges_on he hw hl (mem_singleton_cone ha) hn)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [hf,tau_cover ξ D T a.1] with ω hω h
  obtain ⟨n,hn,h'⟩ := h
  exact hω n hn h'

theorem Picard.error (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (D : Domain d) (hn : 1 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ Contracts ξ K w σ T p D (tau ξ D T n) c ∧
      ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ j : ℕ,
        Weighted P (tau ξ D T n) p T D c (ratio p ^ j * B) (pointLimit X - X j) := by
  obtain ⟨c,hc,hg,B,hB,h⟩ := hx.geometric he hw hl D hn
  refine ⟨c,hc,hg,B,hB,fun j a ha => ?_⟩
  refine cost_fatou (u := fun k => atPoint (X (j+k) - X j) a)
    (fun k => atPoint_meas ((hx.pred _).sub (hx.pred j)).measurable a) ?_
    (Eventually.of_forall fun k => h j k a ha)
  filter_upwards [hx.converges_on he hw hl ha hn] with ω hω
  exact (hω.comp (tendsto_atTop_mono (f := id) (g := fun k : ℕ => j+k)
    (fun k => Nat.le_add_left k j) tendsto_id)).sub tendsto_const_nhds

theorem Picard.limit_bounded (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    InCones ξ T p (pointLimit X) := by
  intro D n hn
  obtain ⟨c,hc,_,B,hB,h⟩ := hx.error he hw hl D hn
  have hb := h 0
  rw [pow_zero,one_mul] at hb
  simpa only [sub_add_cancel] using (hb.bounded hB hc.le).add
    (hx.inCones he hw hl 0 D n hn) he.pos (hx.pred 0).measurable

end WavePLC
