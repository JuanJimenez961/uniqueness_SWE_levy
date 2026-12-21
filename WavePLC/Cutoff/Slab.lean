module

public import WavePLC.Cutoff.Consistency

@[expose] public section

/-!
# Agreement outside the cone for the restricted equation

When the observation point lies outside the cone, the restricted equation
still samples its input only on the cone. Stopping the two integrands first
lets us use equality almost surely at each fixed input point.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}
variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {m : ℕ}
variable {G : RF d Ω}

/-- Equality at fixed points up to the clock is enough for the integrals.
The null set need not be uniform in the integration variables. -/
theorem stopped_congr (hτ : IsStoppingTime ξ.F τ)
    (hH : ξ.Predictable H) (hG : ξ.Predictable G) (hc : Causal a H) (hd : Causal a G)
    (hi : ξ.IsIntegral H I) (hj : ξ.IsIntegral G J)
    (he : ∀ y, atPoint H y =ᵐ[P.restrict (before τ y.1)] atPoint G y) :
    I =ᵐ[P.restrict (before τ a.1)] J := by
  let _ := ξ.isProbability
  obtain ⟨A,hA,heA⟩ := stopped hH hi hc hτ
  obtain ⟨B,hB,heB⟩ := stopped hG hj hd hτ
  refine heA.trans (EventuallyEq.trans (ae_restrict_of_ae
    (hA.congr_ae hB (hH.stopAt hτ) (hG.stopAt hτ) ?_)) heB.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hH.stopAt hτ).measurable
    (hG.stopAt hτ).measurable)).mpr
  apply ae_of_all
  intro y
  filter_upwards [(ae_restrict_iff' (before_meas hτ _)).mp (he y)] with ω hω
  unfold Noise.stopAt
  rw [indicator,indicator]
  split
  · next h => exact hω h.2
  · rfl

theorem onCone_agree (hτ : IsStoppingTime ξ.F τ) (hl : LipschitzWith L σ)
    (hu : ξ.Predictable u) (hv : ξ.Predictable v)
    (hi : ξ.IsIntegral (integrand K (onCone D T (σ ∘ u)) a) I)
    (hj : ξ.IsIntegral (integrand K (onCone D T (σ ∘ v)) a) J)
    (he : ∀ y ∈ D.cone T, atPoint u y =ᵐ[P.restrict (before τ y.1)] atPoint v y) :
    I =ᵐ[P.restrict (before τ a.1)] J := by
  apply stopped_congr hτ (integrand_pred K (onCone_pred D T (hu.comp hl.continuous.measurable)) a)
    (integrand_pred K (onCone_pred D T (hv.comp hl.continuous.measurable)) a)
    (kernel_causal _ _ _) (kernel_causal _ _ _) hi hj
  intro y
  by_cases hy : y ∈ D.cone T
  · filter_upwards [he y hy] with ω hω
    simp only [atPoint,integrand,onCone_eq hy,Function.comp_apply]
    rw [show u (y,ω) = v (y,ω) from hω]
  · exact ae_of_all _ fun ω => by simp only [atPoint,integrand,onCone_zero hy]

theorem Truncated.at_output (hu : Truncated ξ K w σ T p D n u) (hl : LipschitzWith L σ)
    (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n)
    (ht : a.1 ∈ Icc 0 T) :
    ∃ I, ξ.IsIntegral (integrand K (onCone D T (σ ∘ u)) a) I ∧
      I =ᵐ[P.restrict (before τ a.1)] (fun ω => u (a,ω) - w a) := by
  have hp := (trim_predictable ξ n _).mp hu.equation.predictable
  have hh := integrand_pred K (onCone_pred D T (hp.comp hl.continuous.measurable)) a
  have hi := hu.equation.equation a ht
  have hc := onCone_localized D ht K (σ ∘ u)
  have ha := (admissible_iff ξ hn (window_meas D T) (window_fin D T) hc.support).mp hi.1
  obtain ⟨I,hI⟩ := Noise.integral_exists hh ha
  exact ⟨I,hI,agree hn hc hh hI hi hτ hle⟩

theorem consistent_on_slab (hu : Truncated ξ K w σ T p D n u)
    (hv : Truncated ξ K w σ T p D m v)
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (hn : 1 ≤ n) (hm : n ≤ m) (ht : a.1 ∈ Icc 0 T) :
    atPoint u a =ᵐ[P.restrict (before (tau ξ D T n) a.1)] atPoint v a := by
  have hτ := tau_stopping ξ D T n
  obtain ⟨I,hI,hi⟩ := hu.at_output hl hn hτ le_rfl ht
  obtain ⟨J,hJ,hj⟩ := hv.at_output hl (hn.trans hm) hτ (tau_mono ξ D T hm) ht
  have he := onCone_agree hτ hl ((trim_predictable ξ _ _).mp hu.equation.predictable)
    ((trim_predictable ξ _ _).mp hv.equation.predictable) hI hJ
    (fun _ hy => consistent hu hv h hb hw hl hn hm hy)
  filter_upwards [hi.symm.trans (he.trans hj)] with ω hω
  exact sub_left_injective hω

end WavePLC.Cutoff
