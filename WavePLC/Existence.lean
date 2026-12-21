module

public import WavePLC.Convergence

@[expose] public section

/-!
# A fixed point for the full Lévy basis

The residual is compared with X_{j+1}. This argument uses only integrals
of predictable fields and the stopped moment estimate. It does not exchange
a pathwise limit with a stochastic integral.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {Y : RF d Ω}
  {L : ℝ≥0} {a : Point d} {X : ℕ → RF d Ω}

theorem Picard.fixed (hx : Picard ξ K w σ T X) (he : Estimates ξ K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hY : ξ.Predictable Y)
    (hs : IsStep ξ K w T (σ ∘ pointLimit X) Y) :
    Modification P T Y (pointLimit X) := by
  intro a ht
  let D := Domain.singleton a.2
  have ha : a ∈ D.cone T := mem_singleton_cone ht
  have hu := predictable_limit hx.pred
  refine cover_equality (tau_stopping ξ D T) (tau_cover ξ D T a.1) ?_
  intro n hn
  obtain ⟨c,_,hg,B,hB,h⟩ := hx.error he hw hl D hn
  apply zero_stopped_difference he.pos hY.measurable hu.measurable
  apply iterated_bound_zero he.pos (ENNReal.mul_ne_top hB (weight_fin c a.1))
  intro m
  refine cost_fatou (u := fun j => atPoint (Y - X (j+1)) a)
    (fun j => atPoint_meas (hY.sub (hx.pred _)).measurable a) ?_ ?_
  · filter_upwards [hx.converges_on he hw hl ha hn] with ω hω
    exact tendsto_const_nhds.sub (hω.comp (tendsto_add_atTop_nat 1))
  · filter_upwards [eventually_ge_atTop m] with j hj
    refine (hg hu (hx.pred j) hs (hx.step j) (h j) a ha).trans ?_
    rw [← mul_assoc (ratio p),← pow_succ',mul_assoc]
    exact mul_le_mul_left (pow_le_pow_of_le_one zero_le (ratio_lt he.pos).le (Nat.le_succ_of_le hj)) _

theorem Picard.solution (hx : Picard ξ K w σ T X) (h : SmallJumps ξ p)
    (hb : K.SliceBound p T) (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    IsMildSolution ξ K w σ T (pointLimit X) := by
  have he := standard_estimates h hb
  have hu := predictable_limit hx.pred
  have hc := hx.limit_bounded he hw hl
  obtain ⟨Y,hY,_,hs⟩ := convolution_exists h hb hw (hu.comp hl.continuous.measurable)
    (hc.lipschitz h.pos hl)
  have heq := hx.fixed he hw hl hY hs
  refine ⟨hu,fun a ht => integral_of_ae_eq (hs a ht) ?_⟩
  filter_upwards [heq a ht] with ω hω
  exact congrArg (· - w a) hω

/-- Existence and uniqueness for either admissible wave kernel. -/
theorem existence_uniqueness (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ u : RF d Ω, IsMildSolution ξ K w σ T u ∧ InCones ξ T p u ∧
      ∀ v, IsMildSolution ξ K w σ T v → InClass ξ T p v → Modification P T u v := by
  obtain ⟨X,hx⟩ := picard_exists h hb hw hl
  have he := standard_estimates h hb
  have hu := hx.solution h hb hw hl
  have hc := hx.limit_bounded he hw hl
  exact ⟨_,hu,hc,fun _ hv hb => unique_in_class he hl hu hv hc.inClass hb⟩

end WavePLC
