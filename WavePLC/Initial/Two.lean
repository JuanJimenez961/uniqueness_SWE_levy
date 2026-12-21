module

public import WavePLC.Initial.Disk

@[expose] public section

/-!
# The planar displacement

Differentiation is performed on the fixed unit disk. Only the prescribed
first derivative of u is used. No derivative of the singular kernel is taken.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {u v : Space 2 → ℝ} {t : ℝ}

namespace Disk

def value (u : Space 2 → ℝ) (a : Point 2) (y : Space 2) :=
  a.1 * u (a.2 + a.1 • y)

def change (u : Space 2 → ℝ) (a : Point 2) (y : Space 2) :=
  u (a.2 + a.1 • y) + a.1 * fderiv ℝ u (a.2 + a.1 • y) y

theorem value_continuous (h : Continuous u) : Continuous (Function.uncurry (value u)) := by
  unfold Function.uncurry value
  fun_prop

theorem change_continuous (h : ContDiff ℝ 1 u) :
    Continuous (Function.uncurry (change u)) := by
  have hu := h.continuous
  have hd := h.continuous_fderiv one_ne_zero
  unfold Function.uncurry change
  fun_prop

theorem weighted_deriv (h : ContDiff ℝ 1 u) (x y : Space 2) (t : ℝ) :
    HasDerivAt (fun r => weighted (value u) (r,x) y) (weighted (change u) (t,x) y) t := by
  have hac : HasDerivAt (fun r : ℝ => x + r • y) y t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
  have hd := ((h.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t hac
  simpa only [Function.comp_apply,one_mul,Pi.mul_apply,weighted,value,change] using
    ((hasDerivAt_id' t).mul hd).mul_const (greenTwo 1 y)

theorem derivative (h : ContDiff ℝ 1 u) (x : Space 2) (t : ℝ) :
    HasDerivAt (fun r => ∫ y, weighted (value u) (r,x) y)
      (∫ y, weighted (change u) (t,x) y) t := by
  have hv := value_continuous h.continuous
  have hc := change_continuous h
  obtain ⟨g,hg,hb⟩ := domination hc ((isCompact_closedBall t 1).prod
    (isCompact_singleton (x := x)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => weighted (value u) (r,x)) (F' := fun r => weighted (change u) (r,x))
    (closedBall_mem_nhds t zero_lt_one) (Eventually.of_forall fun r => meas hv (r,x))
    (integrable hv (t,x)) (meas hc (t,x)) ?_ hg ?_).2
  · exact ae_of_all _ fun y r hr => hb (r,x) ⟨hr,rfl⟩ y
  · exact ae_of_all _ fun y r _ => weighted_deriv h x y r

end Disk

def displacementTwo (u : Space 2 → ℝ) (a : Point 2) :=
  ∫ y, Disk.weighted (Disk.change u) a y

theorem displacementTwo_continuous (h : ContDiff ℝ 1 u) : Continuous (displacementTwo u) :=
  Disk.continuous (Disk.change_continuous h)

theorem displacementTwo_derivative (h : ContDiff ℝ 1 u) (x : Space 2) (ht : 0 < t) :
    HasDerivAt (fun r => waveConvolution greenTwo u (r,x)) (displacementTwo u (t,x)) t := by
  refine (Disk.derivative h x t).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr using disk_integral u x hr

theorem DataTwo.freeWave (h : DataTwo u v) (T : ℝ) : FreeWave T (free greenTwo u v) := by
  obtain ⟨Q,hQ,hv⟩ := h.velocity
  exact free_of_derivative h.displacement.continuous (bounded_two_velocity hQ hv T)
    (continuous_free (displacementTwo_continuous h.displacement) T)
    (fun a ht => displacementTwo_derivative h.displacement a.2 ht)

theorem DataTwo.integrable (h : DataTwo u v) (a : Point 2) :
    Integrable (fun y => greenTwo a.1 (y-a.2) * u y) ∧
    Integrable (fun y => greenTwo a.1 (y-a.2) * v y) := by
  obtain ⟨Q,hQ,hv⟩ := h.velocity
  have hu := h.displacement.continuous
  exact ⟨integrable_two hQ ((data_bounded hu).localLp hu.measurable Q) a,
    integrable_two hQ hv a⟩

end WavePLC
