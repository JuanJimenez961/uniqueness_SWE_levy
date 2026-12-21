module

public import WavePLC.Initial.Data

@[expose] public section

/-!
# The one-dimensional displacement

Use the volume-preserving identification of the spatial line with ℝ.
The fundamental theorem of calculus differentiates the two moving endpoints
for continuous initial displacement.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {u v : Space 1 → ℝ} {t : ℝ}

/-- The Euclidean line with its standard volume. -/
def axis : ℝ ≃ₗᵢ[ℝ] Space 1 := LinearIsometryEquiv.symm
  { toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
    norm_map' := by
      intro x
      change ‖x 0‖ = ‖x‖
      simp [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs] }

/-- The one-dimensional formula for the integral of the p-th power of G. -/
theorem greenOne_power {p r : ℝ} (hp : 0 < p) (_hr : 0 < r) :
    cost volume p (greenOne r) = ENNReal.ofReal ((2:ℝ)^(1-p) * r) := by
  have h : axis ⁻¹' ball (0:Space 1) r = Ioo (-r) r := by
    ext x
    simp [Real.norm_eq_abs,abs_lt]
  rw [greenOne_mass hp,← axis.measurePreserving.measure_preimage measurableSet_ball.nullMeasurableSet,
    h,Real.volume_Ioo,Real.eNorm_eq_ofReal_abs,abs_of_pos (by norm_num : 0 < (1:ℝ)/2),
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp.le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div,Real.inv_rpow (by norm_num),Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_one]
  ring

theorem line_integral (u : Space 1 → ℝ) (x : Space 1) (ht : 0 < t) :
    waveConvolution greenOne u (t,x) =
      1/2 * ∫ r in (-t)..t, u (x + axis r) := by
  let f := fun y => greenOne t (y-x) * u y
  have he (r : ℝ) : f (axis r + x) = (1/2:ℝ) *
      (Ioo (-t) t).indicator (fun s => u (x + axis s)) r := by
    simp only [f,greenOne,add_sub_cancel_left,axis.norm_map,Real.norm_eq_abs,
      abs_lt,indicator,mem_Ioo,add_comm (axis r) x]
    split <;> simp
  change (∫ y, f y) = _
  rw [← integral_add_right_eq_self f x,← axis.measurePreserving.integral_comp
    axis.toHomeomorph.measurableEmbedding (fun y => f (y+x))]
  simp_rw [he]
  rw [integral_const_mul,integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le (by linarith : -t ≤ t), integral_Ioc_eq_integral_Ioo]

def displacementOne (u : Space 1 → ℝ) (a : Point 1) :=
  (1/2:ℝ) * (u (a.2 + axis (-a.1)) + u (a.2 + axis a.1))

theorem displacementOne_continuous (hu : Continuous u) : Continuous (displacementOne u) := by
  unfold displacementOne
  fun_prop

theorem displacementOne_derivative (hu : Continuous u) (x : Space 1) (ht : 0 < t) :
    HasDerivAt (fun r => waveConvolution greenOne u (r,x)) (displacementOne u (t,x)) t := by
  let f := fun r => u (x + axis r)
  have hf : Continuous f := by unfold f; fun_prop
  have hr := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hl := intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable (-t) 0)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hd := ((hl.comp t (hasDerivAt_neg t)).add hr).const_mul (1/2)
  rw [neg_mul_neg,mul_one] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [line_integral u x hs]
  simp only [Function.comp_apply,Pi.add_apply]
  rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]

theorem DataOne.freeWave (h : DataOne u v) (T : ℝ) : FreeWave T (free greenOne u v) :=
  free_of_derivative h.displacement (bounded_one_velocity h.velocity h.bounded T)
    (continuous_free (displacementOne_continuous h.displacement) T)
    (fun a ht => displacementOne_derivative h.displacement a.2 ht)

theorem DataOne.integrable (h : DataOne u v) (a : Point 1) :
    Integrable (fun y => greenOne a.1 (y-a.2) * u y) ∧
    Integrable (fun y => greenOne a.1 (y-a.2) * v y) :=
  ⟨integrable_one h.displacement.measurable (data_bounded h.displacement) a,
    integrable_one h.velocity h.bounded a⟩

end WavePLC
