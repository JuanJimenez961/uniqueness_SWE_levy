module

public import WavePLC.Cutoff.Tail

@[expose] public section

/-!
# Appendix A. Stopping and deleting jumps

The output time is deterministic. Both the integrand and the integral
can be stopped there. To compare two noises, first subtract the two
integrals. For a wave integrand the deleted sum vanishes on t ≤ τ
because only times strictly less than t contribute.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}

/-- Difference of the full and truncated integrals on a finite-volume set. -/
theorem deletion (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hj : (trim ξ n).IsIntegral H J)
    (hn : 1 ≤ n) (hm : MeasurableSet S) (hp : ∀ y ∈ S, 0 < y.1)
    (hf : base d S ≠ ∞) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) :
    ∀ᵐ ω ∂P, I ω - J ω = ∫ a in deleted d n, jump H ω a ∂ξ.N ω := by
  let _ := ξ.isProbability
  obtain ⟨φ,hφ,h₁⟩ := hi.2.exists_seq_tendsto_ae
  obtain ⟨ψ,hψ,h₂⟩ := (hj.2.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,difference_limit hH hi.1 hn hm hp hf hs] with ω hw1 hw2 hw3
  exact tendsto_nhds_unique ((hw1.comp hψ.tendsto_atTop).sub hw2)
    (hw3.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))

theorem deletion_with_support (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hj : (trim ξ n).IsIntegral H J)
    (hn : 1 ≤ n) (hs : ∀ ω y, y ∉ window D T → H (y,ω) = 0) :
    ∀ᵐ ω ∂P, I ω - J ω = ∫ z in bigWindow D T n, jump H ω z ∂ξ.N ω := by
  filter_upwards [deletion hH hi hj hn (window_meas D T)
    (fun _ hy => hy.1.1) (window_fin D T) hs] with ω hw
  rw [hw]
  let A : Set (Mark d) := Prod.fst ⁻¹' window D T
  have he : bigWindow D T n = A ∩ deleted d n := by ext; rfl
  have hm : MeasurableSet A := (window_meas _ _).preimage measurable_fst
  rw [he,← Measure.restrict_restrict hm]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [jump,hs ω z.1 hz,zero_mul])).symm

theorem deletion_on_window (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hj : (trim ξ n).IsIntegral H J)
    (hn : 1 ≤ n) (ha : Localized D T a H) :
    ∀ᵐ ω ∂P, I ω - J ω = ∫ z in bigWindow D T n, jump H ω z ∂ξ.N ω :=
  deletion_with_support hH hi hj hn ha.support

/-- Stopping a causal integrand changes no integral before the clock. -/
theorem stopped (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hc : Causal a H) (hτ : IsStoppingTime ξ.F τ) :
    ∃ J, ξ.IsIntegral (Noise.stopAt τ H) J ∧ I =ᵐ[P.restrict (before τ a.1)] J := by
  have ha : ξ.admissible (Noise.stopAt τ H) := ξ.admissible_mono hi.1
    (Noise.abs_indicator_le _ _)
  obtain ⟨J,hj⟩ := Noise.integral_exists (hH.stopAt hτ) ha
  exact ⟨J,hj,hi.locality hj (before_meas hτ _) (fun _ hw y => (hc.on_event hw y).symm)⟩

/-- The wave kernel removes the endpoint even at the path's first jump. -/
theorem deleted_zero (ha : Localized D T a H) {ω : Ω}
    (hw : ω ∈ before (tau ξ D T n) a.1) :
    (∫ z in bigWindow D T n, jump H ω z ∂ξ.N ω) = 0 := by
  have hz := (before_tau ha.time.1).mp hw
  have he : jump H ω =ᵐ[(ξ.N ω).restrict (bigWindow D T n)] 0 := by
    rw [EventuallyEq,ae_restrict_iff' (bigWindow_meas _ _ _),ae_iff]
    refine measure_mono_null (fun z hn => ?_) hz
    have hm := not_imp.mp hn
    have hne : H (z.1,ω) ≠ 0 := fun h => hm.2 (by simp [jump,h])
    exact ⟨hm.1,(ha.causal _ _ hne).lt⟩
  rw [integral_congr_ae he]
  simp

theorem agree (hn : 1 ≤ n) (ha : Localized D T a H)
    (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I) (hj : (trim ξ n).IsIntegral H J)
    (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n) :
    I =ᵐ[P.restrict (before τ a.1)] J := by
  filter_upwards [ae_restrict_of_ae (deletion_on_window hH hi hj hn ha),
    ae_restrict_mem (before_meas hτ _)] with ω hw hw'
  exact sub_eq_zero.mp (hw.trans (deleted_zero ha (before_sub hle _ hw')))

/-- The stopped convolution identity used in the PLC comparison. -/
theorem local_identity (hn : 1 ≤ n) (ha : Localized D T a H)
    (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n) :
    ∃ J, (trim ξ n).IsIntegral (Noise.stopAt τ H) J ∧
      I =ᵐ[P.restrict (before τ a.1)] J := by
  have ht := (trim_predictable ξ n H).mpr hH
  have had := (admissible_iff ξ hn (window_meas D T) (window_fin D T) ha.support).mpr hi.1
  obtain ⟨A,hA⟩ := Noise.integral_exists ht had
  obtain ⟨J,hj,he⟩ := stopped ht hA ha.causal hτ
  exact ⟨J,hj,(agree hn ha hH hi hA hτ hle).trans he⟩

end WavePLC.Cutoff
