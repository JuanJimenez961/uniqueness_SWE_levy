module

public import WavePLC.Equation

@[expose] public section

/-!
# The initial velocity

We work with a local Lebesgue class, allowing exponent infinity and an
arbitrary almost everywhere representative. The integral is a Borel
function of the observation point. The finite propagation radius allows
Hölder's inequality on one fixed bounded ball for the whole cylinder.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {p q T : ℝ} {Q : ℝ≥0∞} {G : ℝ → Space d → ℝ}
  {K : WaveKernel d} {u v : Space d → ℝ} {a : Point d}

/-- Membership on every bounded ball, also at the exponent ∞. -/
def LocalLp (Q : ℝ≥0∞) (v : Space d → ℝ) :=
  ∀ R : ℝ, 0 < R → MemLp v Q (volume.restrict (closedBall 0 R))

theorem LocalLp.aemeasurable (h : LocalLp Q v) : AEMeasurable v volume := by
  have hm (n : ℕ) : AEMeasurable v (volume.restrict (closedBall 0 (n:ℝ))) :=
    ((h (n+1) (by positivity)).mono_measure (Measure.restrict_mono
      (closedBall_subset_closedBall (by linarith : (n:ℝ) ≤ n+1)) le_rfl)).aestronglyMeasurable.aemeasurable
  simpa only [iUnion_closedBall_nat,Measure.restrict_univ] using aemeasurable_iUnion_iff.mpr hm

theorem LocalLp.finite (h : LocalLp Q v) (hq : 0 < q) (hle : ENNReal.ofReal q ≤ Q)
    {R : ℝ} (hR : 0 < R) : cost (volume.restrict (closedBall 0 R)) q v ≠ ∞ := by
  let _ : IsFiniteMeasure (volume.restrict (closedBall (0:Space d) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hf := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top ((h R hR).mono_exponent hle)
  rw [ENNReal.toReal_ofReal hq.le] at hf
  exact hf.ne

/-- The kernels are even in their spatial variable. -/
def waveConvolution (G : ℝ → Space d → ℝ) (v : Space d → ℝ) (a : Point d) :=
  ∫ y, G a.1 (y-a.2) * v y

/-- Read the Green function at a time lag t, using any fixed positive
input time. The value s = 1 works also at t = 0. -/
def Matches (K : WaveKernel d) (G : ℝ → Space d → ℝ) :=
  ∀ (a : Point d) y, K.val (a.1+1,a.2) (1,y) = G a.1 (y-a.2)

theorem matches_one : Matches waveOne greenOne := by
  intro a y
  rw [waveOne_slice _ zero_lt_one]
  simp

theorem matches_two : Matches waveTwo greenTwo := by
  intro a y
  rw [waveTwo_slice _ zero_lt_one]
  simp

theorem Matches.meas (h : Matches K G) :
    Measurable fun z : Point d × Space d => G z.1.1 (z.2-z.1.2) := by
  simp_rw [← h _ _]
  exact K.lower.measurable.comp (show Measurable (fun z : Point d × Space d =>
    ((z.1.1+1,z.1.2),((1:ℝ),z.2))) by fun_prop)

theorem Matches.support (h : Matches K G) {y : Space d} (hne : G a.1 (y-a.2) ≠ 0) :
    dist y a.2 < a.1 := by
  rw [← h] at hne
  simpa using (K.causal _ _ hne).2

theorem Matches.zero (h : Matches K G) (v : Space d → ℝ) (ht : a.1 ≤ 0) :
    waveConvolution G v a = 0 := by
  have he (y : Space d) : G a.1 (y-a.2) = 0 := by
    by_contra hn
    exact ht.not_gt (dist_nonneg.trans_lt (h.support hn))
  simp [waveConvolution,he]

theorem Matches.convolution_meas (h : Matches K G) (hv : AEMeasurable v volume) :
    Measurable (waveConvolution G v) := by
  have he : waveConvolution G v = waveConvolution G (hv.mk v) := by
    funext a
    apply integral_congr_ae
    filter_upwards [hv.ae_eq_mk] with y hy using congrArg (_ * ·) hy
  rw [he]
  exact (h.meas.mul (hv.measurable_mk.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem Matches.holder (h : Matches K G) (hpq : p.HolderConjugate q)
    (hv : LocalLp Q v) (hle : ENNReal.ofReal q ≤ Q)
    (hb : K.SliceBound p (T+1)) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a : Point d, a.1 ∈ Ioc 0 T → ‖a.2‖ ≤ R →
      (∫⁻ y, ‖G a.1 (y-a.2) * v y‖ₑ) ≤ C := by
  obtain ⟨A,ha,hb⟩ := hb
  let S := closedBall (0:Space d) (R + |T|)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hf : cost (volume.restrict S) q v ≠ ∞ := hv.finite hpq.symm.pos hle (by positivity)
  refine ⟨A ^ (1/p) * (cost (volume.restrict S) q v) ^ (1/q),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.nonneg) ha)
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.nonneg) hf),?_⟩
  intro a ht hx
  have hs (y : Space d) (hy : y ∉ S) : G a.1 (y-a.2) = 0 := by
    by_contra hn
    have hh := h.support hn
    apply hy
    refine (dist_triangle y a.2 0).trans ?_
    rw [dist_zero_right,add_comm R]
    exact add_le_add (hh.le.trans (ht.2.trans (le_abs_self _))) hx
  have he (y : Space d) : ‖G a.1 (y-a.2) * v y‖ₑ =
      ‖G a.1 (y-a.2)‖ₑ * ‖S.indicator v y‖ₑ := by
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy,eNorm_mul]
    · simp [hs y hy]
  have hg : Measurable (fun y => G a.1 (y-a.2)) := h.meas.comp measurable_prodMk_left
  have hm := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hg.eNorm.aemeasurable
    (hv.aemeasurable.indicator hS).eNorm
  have hc := hb (a.1+1,a.2) ⟨by dsimp; linarith [ht.1],add_le_add_left ht.2 _⟩
    1 ⟨zero_lt_one,by dsimp; linarith [ht.1]⟩
  simp_rw [h a] at hc
  simp_rw [he]
  refine hm.trans ?_
  rw [← cost_indicator hpq.symm.pos hS]
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hc (one_div_nonneg.mpr hpq.nonneg)) _

theorem Matches.velocity (h : Matches K G) (hpq : p.HolderConjugate q)
    (hv : LocalLp Q v) (hle : ENNReal.ofReal q ≤ Q)
    (hb : ∀ S, K.SliceBound p S) (T : ℝ) : FreeWave T (waveConvolution G v) := by
  refine ⟨h.convolution_meas hv.aemeasurable,fun R hR => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.holder hpq hv hle (hb (T+1)) hR
  refine ⟨C.toReal,fun a ht hx => ?_⟩
  by_cases ha : 0 < a.1
  · apply (ENNReal.ofReal_le_iff_le_toReal hC).mp
    rw [← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (hb a ⟨ha,ht.2⟩ hx)
  · simp [h.zero v (not_lt.mp ha)]

theorem Matches.integrable (h : Matches K G) (hpq : p.HolderConjugate q)
    (hv : LocalLp Q v) (hle : ENNReal.ofReal q ≤ Q)
    (hb : ∀ S, K.SliceBound p S) (a : Point d) :
    Integrable (fun y => G a.1 (y-a.2) * v y) := by
  have hg : Measurable (fun y => G a.1 (y-a.2)) := h.meas.comp measurable_prodMk_left
  refine ⟨(hg.aemeasurable.mul hv.aemeasurable).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  by_cases ha : 0 < a.1
  · obtain ⟨C,hC,hb⟩ := h.holder hpq hv hle (hb (a.1+1))
      (R := ‖a.2‖+1) (by positivity)
    exact (hb a ⟨ha,le_rfl⟩ (lt_add_one _).le).trans_lt (lt_top_iff_ne_top.mpr hC)
  · have he (y : Space d) : G a.1 (y-a.2) = 0 := by
      by_contra hn
      exact ha (dist_nonneg.trans_lt (h.support hn))
    simp [he]

end WavePLC
