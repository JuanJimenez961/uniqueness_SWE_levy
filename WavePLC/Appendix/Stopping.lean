module

public import WavePLC.Appendix.Extension

@[expose] public section

/-!
# Appendix A. Stopping at the input time

The event at the observation time is outside the integral. At each
integration time the predictable interval (0,τ] can multiply the input.
The proof uses the locality of the Lévy integral on a measurable event.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Appendix
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {η : ℕ → Clock Ω}

omit [MeasurableSpace Ω] in
theorem upTo_time (H : RF d Ω) (t : ℝ≥0) : NonnegativeTime (Noise.upTo t H) := by
  intro z hz
  by_contra! h
  exact hz (by simp [Noise.upTo,h.not_gt])

omit [MeasurableSpace Ω] in
theorem upTo_agrees (H : RF d Ω) {ω : Ω} (h : ω ∈ before τ (t:ℝ)) (y : Point d) :
    Noise.upTo t H (y,ω) = Noise.upTo t (Noise.stopAt τ H) (y,ω) := by
  have ht : (t : WithTop ℝ≥0) ≤ τ ω := by simpa [before] using h
  rw [Noise.upTo_stopAt, min_eq_left ht]
  rfl

/-- A single deterministic upper limit suffices. No integrability over
longer times is assumed. -/
theorem stop_at_input (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ)
    (hi : BoundedExtension ξ (Noise.upTo t H) I) :
    ∃ J, BoundedExtension ξ (Noise.upTo t (Noise.stopAt τ H)) J ∧
      (before τ (t:ℝ)).indicator I =ᵐ[P] (before τ (t:ℝ)).indicator J := by
  have hp := (hH.stopAt hτ).upTo t
  have hI := (Noise.extension_iff_integral (hH.upTo t)).mp
    ((boundedExtension_iff (hH.upTo t) (upTo_time H t)).mp hi)
  have hm : ξ.admissible (Noise.upTo t (Noise.stopAt τ H)) := by
    apply ξ.admissible_mono hI.1
    intro z
    unfold Noise.upTo
    rw [indicator,indicator]
    split
    · exact Noise.abs_indicator_le _ _ _
    · exact le_rfl
  obtain ⟨J,hJ⟩ := Noise.integral_exists hp hm
  refine ⟨J,(boundedExtension_iff hp (upTo_time _ _)).mpr
    ((Noise.extension_iff_integral hp).mpr hJ),?_⟩
  have hb := before_meas hτ (t:ℝ)
  have he := hI.locality hJ hb (fun _ hw => upTo_agrees H hw)
  filter_upwards [(ae_restrict_iff' hb).mp he] with ω hω
  by_cases h : ω ∈ before τ (t:ℝ)
  · simp [h,hω h]
  · simp [h]

/-- The error in the Daniell mean is at most the probability that the
clock rings strictly before the output time. -/
theorem stopped_mean_le (H : RF d Ω) (hτ : IsStoppingTime ξ.F τ) (t : ℝ≥0) :
    boundedMean ξ (Noise.upTo t H - Noise.upTo t (Noise.stopAt τ H)) ≤
      P (before τ (t:ℝ))ᶜ := by
  have hm := before_meas hτ (t:ℝ)
  refine iSup_le fun F => iSup_le fun _ => iSup_le fun hd =>
    iSup_le fun J => iSup_le fun hj => ?_
  have he := (Noise.simple_value_iff.mp hj).2.locality ξ.isIntegral_zero hm (by
    intro ω hw y
    have hh := hd (y,ω)
    simpa [upTo_agrees H hw y] using hh)
  refine le_trans ?_ (show (∫⁻ ω, (before τ (t:ℝ))ᶜ.indicator
      (fun _ => (1:ℝ≥0∞)) ω ∂P) ≤ _ by rw [lintegral_indicator_const hm.compl,one_mul])
  apply lintegral_mono_ae
  filter_upwards [(ae_restrict_iff' hm).mp he] with ω hω
  by_cases hw : ω ∈ before τ (t:ℝ)
  · simp [hw,hω hw]
  · simpa only [indicator_of_mem (mem_compl hw)] using (min_le_left 1 ‖J ω‖ₑ)

theorem stopped_mean_limit (hη : OtherClocks ξ η) (H : RF d Ω) (t : ℝ≥0) :
    Tendsto (fun j => boundedMean ξ (Noise.upTo t H - Noise.upTo t (Noise.stopAt (η j) H)))
      atTop (𝓝 0) := by
  let _ := ξ.isProbability
  let F := fun j => (before (η j) (t:ℝ))ᶜ.indicator (fun _ => (1:ℝ≥0∞))
  have hm (j) := (before_meas (hη.stopping j) (t:ℝ)).compl
  have hh : Tendsto (fun j => ∫⁻ ω, F j ω ∂P) atTop (𝓝 (∫⁻ _ : Ω, (0:ℝ≥0∞) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun j => measurable_const.indicator (hm j)) _ (by simp)
    · filter_upwards [hη.escape] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω t] with j hj
      have hb : ω ∈ before (η j) (t:ℝ) := by simpa [before] using hj
      simp [hb]
    · exact fun j => ae_of_all _ fun ω => indicator_le_self' (fun _ _ => zero_le) _
  simp only [lintegral_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le)
  intro j
  simpa only [F,lintegral_indicator_const (hm j),one_mul] using
    (stopped_mean_le H (hη.stopping j) t)

/-- Integrability of all stopped inputs implies integrability of the
full input on this interval. Any choice of the stopped integral values
eventually agrees with the full value, almost surely for this fixed t. -/
theorem remove_stopping (hH : ξ.Predictable H) (hη : OtherClocks ξ η)
    {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, BoundedExtension ξ (Noise.upTo t (Noise.stopAt (η j) H)) (Y j)) :
    ∃ I, BoundedExtension ξ (Noise.upTo t H) I ∧
      (∀ᵐ ω ∂P, ∀ᶠ j in atTop, Y j ω = I ω) ∧ TendstoInMeasure P Y atTop I := by
  let _ := ξ.isProbability
  have hp := fun j => (hH.stopAt (hη.stopping j)).upTo t
  have hy := fun j => (Noise.extension_iff_integral (hp j)).mp
    ((boundedExtension_iff (hp j) (upTo_time _ _)).mp (hY j))
  have ha : ξ.admissible (Noise.upTo t H) := by
    filter_upwards [ae_all_iff.mpr (fun j => (hy j).1),hη.escape] with ω hw hs
    obtain ⟨j,hj⟩ := (hs t).exists
    have hb : ω ∈ before (η j) (t:ℝ) := by simpa [before] using hj
    simp_rw [upTo_agrees H hb]
    exact hw j
  obtain ⟨I,hI⟩ := Noise.integral_exists (hH.upTo t) ha
  have he (j) := (ae_restrict_iff' (before_meas (hη.stopping j) (t:ℝ))).mp
    (hI.locality (hy j) (before_meas (hη.stopping j) (t:ℝ)) (fun _ hw => upTo_agrees H hw))
  have ht : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Y j ω = I ω := by
    filter_upwards [ae_all_iff.mpr he,hη.escape] with ω hw hs
    filter_upwards [hs t] with j hj
    exact (hw j (by simpa [before] using hj)).symm
  refine ⟨I,(boundedExtension_iff (hH.upTo t) (upTo_time H t)).mpr
    ((Noise.extension_iff_integral (hH.upTo t)).mpr hI),ht,?_⟩
  apply tendstoInMeasure_of_tendsto_ae
    (fun j => ((hy j).aemeasurable (hp j)).aestronglyMeasurable)
  filter_upwards [ht] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h => h.symm)

end WavePLC.Appendix
