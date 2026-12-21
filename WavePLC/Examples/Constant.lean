module

public import WavePLC.Examples.Normalization

@[expose] public section

/-!
# The solution for constant forcing

Take zero initial data and σ = 1. With unit drift and no jumps the
solution is t²/2 in both dimensions. We verify the equation directly
and then identify the solution supplied by the main theorems.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Examples

variable {d : ℕ} {K : WaveKernel d} {G : ℝ → Space d → ℝ} {p T : ℝ}

def parabola (d : ℕ) : RF d Unit := deterministic (fun a => a.1 ^ 2 / 2)

theorem free_zero_data (G : ℝ → Space d → ℝ) :
    free G (fun _ => 0) (fun _ => 0) = 0 := by
  ext a
  simp [free,waveConvolution]

theorem parabola_moments (d : ℕ) (T : ℝ) (hp : 0 < p) :
    InClass (driftOnly d) T p (parabola d) := by
  have hf := continuous_free (w := fun a : Point d => a.1 ^ 2 / 2) (by fun_prop) T
  exact InCones.inClass fun D n _ => hf.bounded law hp (tau (driftOnly d) D T n) D

theorem parabola_solution (h : Normalized K) (hG : GreenFormula K G) (T : ℝ) :
    DaniellMild (driftOnly d) G (free G (fun _ => 0) (fun _ => 0))
      (fun _ => 1) T (parabola d) := by
  rw [free_zero_data,daniell_iff hG (LipschitzWith.const _)]
  refine ⟨(driftOnly d).deterministic_predictable (by fun_prop),fun a ht => ?_⟩
  obtain ⟨hi,he⟩ := h.integral ht.1
  have hiK : integrand K ((fun _ => (1:ℝ)) ∘ parabola d) a = (fun z => K.val a z.1) := by
    funext z
    exact mul_one _
  rw [hiK]
  simpa only [parabola,deterministic,
    Pi.zero_apply,sub_zero,he] using unit_drift_integral hi

/-- Theorem 3.1(a) on explicit noise and data. -/
theorem line_example (hT : 0 < T) :
    ∃ u : RF 1 Unit,
      DaniellMild (driftOnly 1) greenOne (free greenOne (fun _ => 0) (fun _ => 0))
        (fun _ => 1) T u ∧
      (∀ p : ℝ, 2 ≤ p → InClass (driftOnly 1) T p u) ∧
      Modification law T u (parabola 1) := by
  have h₀ : DataOne (fun _ => 0) (fun _ => 0) :=
    ⟨continuous_const,measurable_const,data_bounded continuous_const⟩
  obtain ⟨u,hu,_,hc,huniq⟩ :=
    SPA.theorem_3_1a (driftOnly 1) hT h₀ (LipschitzWith.const 1)
  exact ⟨u,hu,hc,huniq _ (parabola_solution normalized_one greenFormula_one T)
    (parabola_moments _ _ (by norm_num)).domains⟩

/-- The planar theorem at p = 1, where a nonzero drift is permitted. -/
theorem plane_example (hT : 0 < T) :
    ∃ u : RF 2 Unit,
      DaniellMild (driftOnly 2) greenTwo (free greenTwo (fun _ => 0) (fun _ => 0))
        (fun _ => 1) T u ∧ InClass (driftOnly 2) T 1 u ∧
      Modification law T u (parabola 2) := by
  have h₀ : DataTwo (fun _ => 0) (fun _ => 0) :=
    ⟨contDiff_const,⊤,ENNReal.ofNat_lt_top,fun _ _ => MemLp.zero'⟩
  obtain ⟨u,hu,_,hc,huniq⟩ := SPA.theorem_3_1b (driftOnly 2) hT h₀
    (LipschitzWith.const 1) zero_lt_one (by norm_num) (by simp [smallMoment,driftOnly])
    (fun hh => (lt_irrefl _ hh).elim)
  exact ⟨u,hu,hc,huniq _ (parabola_solution normalized_two greenFormula_two T)
    (parabola_moments _ _ zero_lt_one).domains⟩

end WavePLC.Examples
