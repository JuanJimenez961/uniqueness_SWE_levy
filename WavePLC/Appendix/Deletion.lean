module

public import WavePLC.Appendix.Stopping
public import WavePLC.Cutoff.Deletion

@[expose] public section

/-!
# Appendix A. Comparing the two integrators at a fixed time

Deleting the large marks subtracts a finite sum. The event t ≤ τ may
include a deleted point at t. For each deterministic t this exception
has probability zero. The wave argument in Cutoff.Deletion also works
directly with the strict past of t.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Appendix
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {I J : Ω → ℝ} {t : ℝ≥0} {η : ℕ → Clock Ω}
open Cutoff

def InWindow (D : Domain d) (T : ℝ) (H : RF d Ω) :=
  ∀ ω y, y ∉ window D T → H (y,ω) = 0

omit [MeasurableSpace Ω] in
theorem InWindow.nonnegative (h : InWindow D T H) : NonnegativeTime H := by
  intro z hz
  have hy : z.1 ∈ window D T := by_contra fun h' => hz (h _ _ h')
  exact hy.1.1.le

theorem cutoff_exists_iff (hH : ξ.Predictable H) (h : InWindow D T H) (hn : 1 ≤ n) :
    (∃ I, BoundedExtension ξ H I) ↔ ∃ J, BoundedExtension (trim ξ n) H J := by
  have hp := (trim_predictable ξ n _).mpr hH
  have ha := admissible_iff ξ hn (window_meas D T) (window_fin D T) h
  simp_rw [boundedExtension_iff hH h.nonnegative,boundedExtension_iff hp h.nonnegative,
    Noise.extension_iff_integral hH,Noise.extension_iff_integral hp]
  exact ⟨fun ⟨_,hi⟩ => Noise.integral_exists hp (ha.mpr hi.1),
    fun ⟨_,hj⟩ => Noise.integral_exists hH (ha.mp hj.1)⟩

theorem delete_jumps (hH : ξ.Predictable H) (h : InWindow D T H) (hn : 1 ≤ n)
    (hi : BoundedExtension ξ H I) (hj : BoundedExtension (trim ξ n) H J) :
    ∀ᵐ ω ∂P, I ω - J ω = ∫ z in bigWindow D T n, jump H ω z ∂ξ.N ω := by
  have hp := (trim_predictable ξ n _).mpr hH
  exact deletion_with_support hH
    ((Noise.extension_iff_integral hH).mp ((boundedExtension_iff hH h.nonnegative).mp hi))
    ((Noise.extension_iff_integral hp).mp ((boundedExtension_iff hp h.nonnegative).mp hj))
    hn h

theorem cutoff_fixed_time (hH : ξ.Predictable H) (h : InWindow D T (Noise.upTo t H))
    (hn : 1 ≤ n) (hi : BoundedExtension ξ (Noise.upTo t H) I)
    (hj : BoundedExtension (trim ξ n) (Noise.upTo t H) J) :
    I =ᵐ[P.restrict (before (tau ξ D T n) t)] J := by
  have hw := big_window ξ D T hn
  apply (ae_restrict_iff' (before_meas (tau_stopping ξ D T n) _)).mpr
  filter_upwards [delete_jumps (hH.upTo t) h hn hi hj, first_strict_iff hw,
    first_no_atom hw t] with ω he hs ht hb
  have hτ : (t : WithTop ℝ≥0) ≤ tau ξ D T n ω := by simpa [before] using hb
  have hz := (hs t).mp (lt_of_le_of_ne hτ (Ne.symm ht))
  have h0 : jump (Noise.upTo t H) ω =ᵐ[(ξ.N ω).restrict (bigWindow D T n)] 0 := by
    rw [EventuallyEq,ae_restrict_iff' (bigWindow_meas _ _ _),ae_iff]
    refine measure_mono_null (fun z hne => ?_) hz
    have hh := not_imp.mp hne
    refine ⟨hh.1,?_⟩
    by_contra h'
    exact hh.2 (by simp [jump,Noise.upTo,show ¬z.1.1 ≤ (t:ℝ) from h'])
  exact sub_eq_zero.mp (he.trans ((integral_congr_ae h0).trans (by simp)))

/-- The local identity with the event at the output and the predictable
indicator at the input. It applies to H with or without a diagonal. -/
theorem local_identity (hH : ξ.Predictable H) (h : InWindow D T (Noise.upTo t H))
    (hn : 1 ≤ n) (hi : BoundedExtension ξ (Noise.upTo t H) I)
    (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n) :
    ∃ J, BoundedExtension (trim ξ n) (Noise.upTo t (Noise.stopAt τ H)) J ∧
      (before τ (t:ℝ)).indicator I =ᵐ[P] (before τ (t:ℝ)).indicator J := by
  obtain ⟨A,hA⟩ := (cutoff_exists_iff (hH.upTo t) h hn).mp ⟨I,hi⟩
  have he := cutoff_fixed_time hH h hn hi hA
  obtain ⟨J,hJ,hj⟩ := stop_at_input ((trim_predictable ξ n _).mpr hH) hτ hA
  refine ⟨J,hJ,EventuallyEq.trans ?_ hj⟩
  filter_upwards [(ae_restrict_iff' (before_meas (tau_stopping _ _ _ _) _)).mp he] with ω hω
  by_cases hb : ω ∈ before τ (t:ℝ)
  · simp [hb,hω (before_sub hle _ hb)]
  · simp [hb]

end WavePLC.Appendix
