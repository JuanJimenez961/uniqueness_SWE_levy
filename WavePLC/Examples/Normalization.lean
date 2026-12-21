module

public import WavePLC.Examples.Drift

@[expose] public section

/-!
# Normalization of the two fundamental solutions

For either wave kernel the spatial mass is t − s, and its total mass
on the strict past is t²/2. We also check finiteness of the absolute
integral before using the real integral.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Examples

variable {d : ℕ} {K : WaveKernel d} {a : Point d}

def Normalized (K : WaveKernel d) :=
  ∀ a : Point d, ∀ s ∈ Ioo 0 a.1,
    (∫⁻ y, ‖K.val a (s,y)‖ₑ) = ENNReal.ofReal (a.1-s)

theorem normalized_one : Normalized waveOne := by
  intro a s hs
  have hr := sub_pos.mpr hs.2
  have he := line_integral (fun _ => 1) a.2 hr
  simp only [waveConvolution,mul_one,intervalIntegral.integral_const,smul_eq_mul] at he
  have hi : Integrable (fun y => greenOne (a.1-s) (y-a.2)) := by
    simpa using integrable_one (measurable_const (a := (1:ℝ)))
      (data_bounded continuous_const) (a.1-s,a.2)
  have hn (y : Space 1) : 0 ≤ greenOne (a.1-s) (y-a.2) := by
    unfold greenOne
    split <;> norm_num
  simp_rw [waveOne_slice a hs.1,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),he]
  congr 1
  ring

theorem normalized_two : Normalized waveTwo := by
  intro a s hs
  simp_rw [waveTwo_slice a hs.1]
  rw [lintegral_sub_right_eq_self (fun y => ‖greenTwo (a.1-s) y‖ₑ)]
  have h := greenTwo_mass (p := 1) zero_lt_one (by norm_num) (sub_pos.mpr hs.2)
  norm_num [cost] at h
  exact h

theorem time_mass {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioo 0 t, ENNReal.ofReal (t-s)) = ENNReal.ofReal (t^2 / 2) := by
  have hm : IntegrableOn (fun s => t-s) (Ioo 0 t) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun s => t-s) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hs => sub_nonneg.mpr hs.2.le
  rw [← ofReal_integral_eq_lintegral_ofReal hm hp,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht,intervalIntegral.integral_sub
      (intervalIntegrable_const (c := t)) ((show Continuous (fun s : ℝ => s) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  congr 1
  ring

theorem Normalized.total (h : Normalized K) (ht : 0 ≤ a.1) :
    (∫⁻ y, ‖K.val a y‖ₑ ∂base d) = ENNReal.ofReal (a.1^2 / 2) := by
  have hh (s : ℝ) : (∫⁻ y, ‖K.val a (s,y)‖ₑ) =
      (Ioo 0 a.1).indicator (fun s => ENNReal.ofReal (a.1-s)) s := by
    by_cases hs : s ∈ Ioo 0 a.1
    · rw [indicator_of_mem hs,h a s hs]
    have hz (y : Space d) : K.val a (s,y) = 0 := by
      by_contra hn
      have he := K.causal _ _ hn
      exact hs ⟨he.1,he.lt⟩
    simp [hz,hs]
  rw [base,lintegral_prod _ (K.meas a).eNorm.aemeasurable]
  simp_rw [hh]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self,time_mass ht]

theorem Normalized.integral (h : Normalized K) (ht : 0 ≤ a.1) :
    Integrable (K.val a) (base d) ∧ (∫ y, K.val a y ∂base d) = a.1^2 / 2 := by
  have hi : Integrable (K.val a) (base d) :=
    ⟨(K.meas a).aestronglyMeasurable,(h.total ht).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (K.nonneg a)) hi.aestronglyMeasurable]
  have hh := h.total ht
  simp only [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (K.nonneg a _)] at hh
  rw [hh,ENNReal.toReal_ofReal (by positivity)]

end WavePLC.Examples
