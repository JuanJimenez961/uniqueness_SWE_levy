module

public import WavePLC.Initial.Velocity

@[expose] public section

/-!
# Assumption 1 and the free wave

At positive times we use the derivative of the displacement convolution.
At time zero we use the prescribed displacement. Values at negative times
are an immaterial Borel extension.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {p q T : ℝ} {Q : ℝ≥0∞} {G : ℝ → Space d → ℝ}
  {K : WaveKernel d} {u v : Space d → ℝ} {a : Point d}

def LocallyBoundedData (v : Space d → ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ y : Space d, ‖y‖ ≤ R → |v y| ≤ C

structure DataOne (u v : Space 1 → ℝ) : Prop where
  displacement : Continuous u
  velocity : Measurable v
  bounded : LocallyBoundedData v

structure DataTwo (u v : Space 2 → ℝ) : Prop where
  displacement : ContDiff ℝ 1 u
  velocity : ∃ Q : ℝ≥0∞, 2 < Q ∧ LocalLp Q v

def free (G : ℝ → Space d → ℝ) (u v : Space d → ℝ) (a : Point d) :=
  if 0 < a.1 then waveConvolution G v a +
    deriv (fun r => waveConvolution G u (r,a.2)) a.1 else u a.2

@[simp] theorem free_zero (G : ℝ → Space d → ℝ) (u v : Space d → ℝ) (x : Space d) :
    free G u v (0,x) = u x := by simp [free]

theorem data_bounded (hu : Continuous u) : LocallyBoundedData u := by
  intro R _
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:Space d) R).exists_bound_of_continuousOn hu.continuousOn
  exact ⟨C,fun y hy => by simpa only [Real.norm_eq_abs] using h y (mem_closedBall_zero_iff.mpr hy)⟩

theorem LocallyBoundedData.localLp (h : LocallyBoundedData v) (hv : Measurable v) (Q : ℝ≥0∞) :
    LocalLp Q v := by
  intro R hR
  let _ : IsFiniteMeasure (volume.restrict (closedBall (0:Space d) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  obtain ⟨C,h⟩ := h R hR
  refine MemLp.of_bound hv.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  rw [Real.norm_eq_abs]
  exact h _ (mem_closedBall_zero_iff.mp hx)

theorem continuous_free {w : Point d → ℝ} (h : Continuous w) (T : ℝ) : FreeWave T w := by
  refine ⟨h.measurable,fun R _ => ?_⟩
  obtain ⟨C,hb⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:Space d) R)).exists_bound_of_continuousOn
    (h.continuousOn (s := Icc 0 T ×ˢ closedBall 0 R))
  exact ⟨C,fun a ht hx => by simpa only [Real.norm_eq_abs] using hb a ⟨ht,mem_closedBall_zero_iff.mpr hx⟩⟩

theorem free_of_derivative {w : Point d → ℝ}
    (hu : Continuous u) (hv : FreeWave T (waveConvolution G v)) (hw : FreeWave T w)
    (hd : ∀ a : Point d, 0 < a.1 →
      HasDerivAt (fun r => waveConvolution G u (r,a.2)) (w a) a.1) :
    FreeWave T (free G u v) := by
  have he : free G u v = fun a => if 0 < a.1 then waveConvolution G v a + w a else u a.2 := by
    funext a
    by_cases ha : 0 < a.1
    · simp [free,ha,(hd a ha).deriv]
    · simp [free,ha]
  rw [he]
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (hv.measurable.add hw.measurable) (hu.measurable.comp measurable_snd),?_⟩
  intro R hR
  obtain ⟨A,ha⟩ := hv.localBound R hR
  obtain ⟨B,hb⟩ := hw.localBound R hR
  obtain ⟨C,hc⟩ := data_bounded hu R hR
  refine ⟨max (A+B) C,fun a ht hx => ?_⟩
  split
  · exact le_max_of_le_left ((abs_add_le _ _).trans (add_le_add (ha a ht hx) (hb a ht hx)))
  · exact le_max_of_le_right (hc _ hx)

theorem bounded_one_velocity {f : Space 1 → ℝ} (hm : Measurable f)
    (hb : LocallyBoundedData f) (T : ℝ) : FreeWave T (waveConvolution greenOne f) :=
  matches_one.velocity Real.HolderConjugate.two_two (hb.localLp hm _) le_rfl
    (waveOne_bound (by norm_num)) T

theorem integrable_one {f : Space 1 → ℝ} (hm : Measurable f)
    (hb : LocallyBoundedData f) (a : Point 1) :
    Integrable (fun y => greenOne a.1 (y-a.2) * f y) :=
  matches_one.integrable Real.HolderConjugate.two_two (hb.localLp hm _) le_rfl
    (waveOne_bound (by norm_num)) a

theorem planar_exponents (hQ : 2 < Q) :
    ∃ p q : ℝ, p.HolderConjugate q ∧ p < 2 ∧ ENNReal.ofReal q ≤ Q := by
  obtain ⟨q,hq,h2,hqQ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hQ
  have ht : 2 < q := by
    have hh := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr h2
    simpa [ENNReal.toReal_ofReal hq] using hh
  refine ⟨q.conjExponent,q,(Real.HolderConjugate.conjExponent (by linarith : 1 < q)).symm,
    ?_,hqQ.le⟩
  rw [Real.conjExponent,div_lt_iff₀ (by linarith)]
  linarith

theorem bounded_two_velocity {f : Space 2 → ℝ} (hQ : 2 < Q)
    (hf : LocalLp Q f) (T : ℝ) : FreeWave T (waveConvolution greenTwo f) := by
  obtain ⟨p,q,h,hp,hq⟩ := planar_exponents hQ
  exact matches_two.velocity h hf hq (waveTwo_bound h.pos hp) T

theorem integrable_two {f : Space 2 → ℝ} (hQ : 2 < Q)
    (hf : LocalLp Q f) (a : Point 2) :
    Integrable (fun y => greenTwo a.1 (y-a.2) * f y) := by
  obtain ⟨p,q,h,hp,hq⟩ := planar_exponents hQ
  exact matches_two.integrable h hf hq (waveTwo_bound h.pos hp) a

end WavePLC
