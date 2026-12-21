module

public import WavePLC.Appendix.Stopping

@[expose] public section

/-!
# Multiplying a future integrand by a known event

The event must be known at the start of the interval. This is the
multiplier rule used in a proof by time grids. We can also prove it
directly by locality on the event and on its complement.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Appendix
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {η : ℕ → Clock Ω}
variable {A : Set Ω}

def futureEvent (d : ℕ) (A : Set Ω) (t : ℝ≥0) :=
  {z : Point d × Ω | (t : ℝ) < z.1.1 ∧ z.2 ∈ A}

theorem event_predictable (hA : MeasurableSet[ξ.F t] A) :
    ξ.PredictableRegion (futureEvent d A t) := by
  refine ⟨(measurableSet_lt measurable_const measurable_fst.fst).inter
    ((ξ.F.le _ _ hA).preimage measurable_snd),?_⟩
  have he : (fun q : (ℝ≥0 × Ω) × Space d => (((q.1.1 : ℝ), q.2), q.1.2)) ⁻¹'
      futureEvent d A t = Prod.fst ⁻¹' (Ioi t ×ˢ A) := by
    ext z
    simp [futureEvent]
  rw [he]
  exact (measurableSet_predictable_Ioi_prod hA).preimage measurable_fst

theorem multiplier (hH : ξ.Predictable H) (hA : MeasurableSet[ξ.F t] A)
    (ht : ∀ z, H z ≠ 0 → (t:ℝ) < z.1.1) (hi : BoundedExtension ξ H I) :
    BoundedExtension ξ ((Prod.snd ⁻¹' A).indicator H) (A.indicator I) := by
  have he : (Prod.snd ⁻¹' A).indicator H = (futureEvent d A t).indicator H := by
    funext z
    by_cases h : H z = 0
    · simp [indicator,h]
    · by_cases ha : z.2 ∈ A
      · exact (indicator_of_mem (show z ∈ Prod.snd ⁻¹' A from ha) H).trans
          (indicator_of_mem (show z ∈ futureEvent d A t from ⟨ht z h,ha⟩) H).symm
      · exact (indicator_of_notMem (show z ∉ Prod.snd ⁻¹' A from ha) H).trans
          (indicator_of_notMem (show z ∉ futureEvent d A t from fun hh => ha hh.2) H).symm
  have hp := (event_predictable hA).indicator hH
  have hh : NonnegativeTime H := fun z hz => t.coe_nonneg.trans (ht z hz).le
  have hI := (Noise.extension_iff_integral hH).mp ((boundedExtension_iff hH hh).mp hi)
  rw [he]
  apply (boundedExtension_iff hp (hh.mono (Noise.abs_indicator_le _ _))).mpr
  apply (Noise.extension_iff_integral hp).mpr
  obtain ⟨J,hJ⟩ := Noise.integral_exists hp (ξ.admissible_mono hI.1 (Noise.abs_indicator_le _ _))
  have hm := ξ.F.le _ _ hA
  have h₁ := hJ.locality hI hm (by
    intro ω hw y
    rw [← he]
    exact indicator_of_mem (show (y,ω) ∈ Prod.snd ⁻¹' A from hw) H)
  have h₂ := hJ.locality ξ.isIntegral_zero hm.compl (by
    intro ω hw y
    rw [← he]
    exact indicator_of_notMem (show (y,ω) ∉ Prod.snd ⁻¹' A from hw) H)
  apply integral_of_ae_eq hJ
  filter_upwards [(ae_restrict_iff' hm).mp h₁,(ae_restrict_iff' hm.compl).mp h₂] with ω h1 h2
  by_cases hw : ω ∈ A
  · simp [hw,h1 hw]
  · simp [hw,h2 hw]

end WavePLC.Appendix
