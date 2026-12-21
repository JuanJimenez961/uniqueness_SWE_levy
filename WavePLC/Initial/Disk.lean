module

public import WavePLC.Initial.Data
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Scaling the two-dimensional kernel to the unit disk

The singularity is in the integrable density G₁. The other factor is
continuous on each compact set of parameters times the closed unit disk.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {u : Space 2 → ℝ} {t : ℝ}

theorem greenTwo_scale (ht : 0 < t) (y : Space 2) :
    greenTwo t (t • y) = t⁻¹ * greenTwo 1 y := by
  have he : t * ‖y‖ < t ↔ ‖y‖ < 1 := by
    simpa using (show t * ‖y‖ < t * 1 ↔ ‖y‖ < 1 from mul_lt_mul_iff_right₀ ht)
  simp only [greenTwo,norm_smul,Real.norm_eq_abs,abs_of_pos ht,he]
  split
  · rw [show t^2 - (t*‖y‖)^2 = t^2 * ((1:ℝ)^2 - ‖y‖^2) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le,
      show 2 * Real.pi * (t * Real.sqrt ((1:ℝ)^2 - ‖y‖^2)) =
        t * (2 * Real.pi * Real.sqrt ((1:ℝ)^2 - ‖y‖^2)) by ring,mul_inv]
  · rw [mul_zero]

theorem disk_integral (u : Space 2 → ℝ) (x : Space 2) (ht : 0 < t) :
    waveConvolution greenTwo u (t,x) =
      ∫ y, (t * u (x + t • y)) * greenTwo 1 y := by
  let f := fun y => greenTwo t y * u (x+y)
  have he : waveConvolution greenTwo u (t,x) = ∫ y, f y := by
    rw [waveConvolution,← integral_add_left_eq_self _ x]
    simp only [f,add_sub_cancel_left]
  have hc := Measure.integral_comp_smul_of_nonneg volume f t (hR := ht.le)
  simp only [Space,finrank_euclideanSpace_fin,smul_eq_mul] at hc
  have ht' := congrArg (fun r : ℝ => t^2 * r) hc
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')] at ht'
  rw [he,← ht',← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only [f]
  rw [greenTwo_scale ht]
  field_simp

namespace Disk

def weighted (F : Point 2 → Space 2 → ℝ) (a : Point 2) (y : Space 2) :=
  F a y * greenTwo 1 y

theorem density : Integrable (greenTwo 1) := by
  simpa only [Real.rpow_one] using greenTwo_power_integrable
    zero_lt_one (show (1:ℝ) < 2 by norm_num) zero_lt_one

variable {F : Point 2 → Space 2 → ℝ}

theorem meas (hF : Continuous (Function.uncurry F)) (a : Point 2) :
    AEStronglyMeasurable (weighted F a) volume :=
  ((hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
    density.aestronglyMeasurable

theorem domination (hF : Continuous (Function.uncurry F)) {S : Set (Point 2)} (hs : IsCompact S) :
    ∃ g : Space 2 → ℝ, Integrable g ∧ ∀ a ∈ S, ∀ y, ‖weighted F a y‖ ≤ g y := by
  obtain ⟨M,hM⟩ := (hs.prod (isCompact_closedBall (0:Space 2) 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨_,density.norm.const_mul M,fun a ha y => ?_⟩
  by_cases hy : ‖y‖ < 1
  · rw [weighted,norm_mul]
    exact mul_le_mul_of_nonneg_right (hM (a,y) ⟨ha,mem_closedBall_zero_iff.mpr hy.le⟩) (norm_nonneg _)
  · simp [weighted,greenTwo,hy]

theorem integrable (hF : Continuous (Function.uncurry F)) (a : Point 2) :
    Integrable (weighted F a) := by
  obtain ⟨g,hg,h⟩ := domination hF (isCompact_singleton (x := a))
  exact hg.mono' (meas hF a) (ae_of_all _ (h a rfl))

theorem continuous (hF : Continuous (Function.uncurry F)) :
    Continuous fun a => ∫ y, weighted F a y := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨g,hg,h⟩ := domination hF (isCompact_closedBall a 1)
  refine continuousAt_of_dominated (Eventually.of_forall (meas hF)) ?_ hg
    (ae_of_all _ fun y => ?_)
  · filter_upwards [closedBall_mem_nhds a zero_lt_one] with b hb using ae_of_all _ (h _ hb)
  · exact ((hF.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

end Disk
end WavePLC
