module

public import WavePLC.Cutoff.Deletion
public import WavePLC.Restriction

@[expose] public section

/-!
# The restricted equations with a fixed cutoff

The bound is now an ordinary moment bound, without stopping. At a point
of the cone the restricted equation uses the same spatial inputs as the
full equation. Before the first deleted jump the two integral values agree.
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

/-- An ordinary local moment bound, with no exceptional event. -/
def LocalMoments (P : Measure Ω) (T p : ℝ) (u : RF d Ω) :=
  ∀ R : ℝ, 0 < R → ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ a ∈ Icc 0 T ×ˢ closedBall (0:Space d) R, cost P p (atPoint u a) ≤ M

theorem LocalMoments.on_cone (h : LocalMoments P T p u) (D : Domain d) (τ : Clock Ω) :
    BoundedOn P τ p (D.cone T) u := by
  obtain ⟨R,hR,hc⟩ := (D.footprint_bounded T).exists_pos_norm_le
  obtain ⟨M,hM,hh⟩ := h R hR
  refine ⟨M,hM,fun a ha => (setLIntegral_le_lintegral _ _).trans (hh a ?_)⟩
  exact ⟨ha.1,mem_closedBall_zero_iff.mpr (hc _ (D.in_footprint ha))⟩

theorem LocalMoments.inCones (h : LocalMoments P T p u) (ξ : Noise d P) :
    InCones ξ T p u :=
  fun D _ _ => h.on_cone D _

theorem local_iff_restricted (ξ : Noise d P) (D : Domain d) (hn : 1 ≤ n) :
    LocalMoments P T p u ↔ RestrictedClass (trim ξ n) T p D u := by
  constructor
  · intro h j _ R hR
    obtain ⟨M,hM,hh⟩ := h R hR
    exact ⟨M,hM,fun a ha => (setLIntegral_le_lintegral _ _).trans (hh a ha)⟩
  · intro h R hR
    obtain ⟨M,hM,hh⟩ := h n hn R hR
    refine ⟨M,hM,fun a ha => ?_⟩
    have he : before (tau (trim ξ n) D T n) a.1 = univ := by
      ext ω
      simp [before,tau_trim]
      exact le_top
    simpa only [stoppedCost,he,Measure.restrict_univ] using hh a ha

structure Truncated (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T p : ℝ) (D : Domain d) (n : ℕ) (u : RF d Ω) : Prop where
  equation : IsRestricted (trim ξ n) K w σ T D u
  moments : LocalMoments P T p u

theorem truncated_exists (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (D : Domain d) (hn : 1 ≤ n) :
    ∃ u, Truncated ξ K w σ T p D n u ∧
      ∀ v, Truncated ξ K w σ T p D n v → Modification P T u v := by
  have hs := small_unchanged h hn
  obtain ⟨X,hX,hbX,_⟩ := existence_uniqueness hs hb hw hl
  obtain ⟨u,hu,hc,_,huniq⟩ := past_light_cone hs hb hw hl hX hbX D
  exact ⟨u,⟨hu,(local_iff_restricted ξ D hn).mpr hc⟩,fun _ hv =>
    huniq _ hv.equation ((local_iff_restricted ξ D hn).mp hv.moments)⟩

/-- On Q and before τ, u agrees pointwise almost surely with one step of
the original mild equation. The step is defined on the entire slab. -/
structure SolvesUntil (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (D : Domain d) (τ : Clock Ω) (u : RF d Ω) : Prop where
  predictable : ξ.Predictable u
  step : ∃ X, IsStep ξ K w T (σ ∘ u) X ∧ ∀ a ∈ D.cone T,
    atPoint X a =ᵐ[P.restrict (before τ a.1)] atPoint u a

theorem until_full (hu : IsMildSolution ξ K w σ T u) (D : Domain d) (τ : Clock Ω) :
    SolvesUntil ξ K w σ T D τ u :=
  ⟨hu.predictable,u,hu.equation,fun _ _ => EventuallyEq.refl _ _⟩

theorem Truncated.until (hv : Truncated ξ K w σ T p D n v) (h : SmallJumps ξ p)
    (hb : K.SliceBound p T) (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n) :
    SolvesUntil ξ K w σ T D τ v := by
  have hpr := (trim_predictable ξ n v).mp hv.equation.predictable
  have hσ := hpr.comp hl.continuous.measurable
  obtain ⟨X,_,_,hs⟩ := convolution_exists h hb hw hσ
    ((hv.moments.inCones ξ).lipschitz h.pos hl)
  refine ⟨hpr,X,hs,fun a ha => ?_⟩
  have htrim := hv.equation.equation a ha.1
  rw [cone_integrand ha] at htrim
  have he := agree hn ((kernel_causal _ _ _).localized ha)
    (integrand_pred K hσ a) (hs a ha.1) htrim hτ hle
  filter_upwards [he] with ω hω
  exact sub_left_injective hω

theorem until_unique (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : SolvesUntil ξ K w σ T D τ u) (hv : SolvesUntil ξ K w σ T D τ v)
    (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n)
    (hbu : BoundedOn P τ p (D.cone T) u) (hbv : BoundedOn P τ p (D.cone T) v)
    (ha : a ∈ D.cone T) :
    atPoint u a =ᵐ[P.restrict (before τ a.1)] atPoint v a := by
  obtain ⟨X,hX,hx⟩ := hu.step
  obtain ⟨Y,hY,hy⟩ := hv.step
  have hstep : DifferenceStep ξ K w D T p τ L (u-v) (u-v) :=
    IsStep.compare he.pos hl hu.predictable hv.predictable hX hY
      (fun y h => (hx y h).symm) (fun y h => (hy y h).symm)
  exact zero_stopped_difference he.pos hu.predictable.measurable hv.predictable.measurable
    (hstep.fixed_zero he hn hτ hle (hbu.sub hbv he.pos hv.predictable.measurable) ha)

theorem consistent (hu : Truncated ξ K w σ T p D n u) (hv : Truncated ξ K w σ T p D m v)
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (hn : 1 ≤ n) (hm : n ≤ m) (ha : a ∈ D.cone T) :
    atPoint u a =ᵐ[P.restrict (before (tau ξ D T n) a.1)] atPoint v a := by
  have ht := tau_stopping ξ D T n
  exact until_unique (standard_estimates h hb) hl (hu.until h hb hw hl hn ht le_rfl)
    (hv.until h hb hw hl (hn.trans hm) ht (tau_mono ξ D T hm)) hn ht le_rfl
    (hu.moments.on_cone _ _) (hv.moments.on_cone _ _) ha

theorem agrees_with_full (hu : IsMildSolution ξ K w σ T u) (hc : InCones ξ T p u)
    (hv : Truncated ξ K w σ T p D n v) (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hn : 1 ≤ n) (ha : a ∈ D.cone T) :
    atPoint u a =ᵐ[P.restrict (before (tau ξ D T n) a.1)] atPoint v a := by
  have ht := tau_stopping ξ D T n
  exact until_unique (standard_estimates h hb) hl (until_full hu _ _)
    (hv.until h hb hw hl hn ht le_rfl) hn ht le_rfl (hc D n hn) (hv.moments.on_cone _ _) ha

end WavePLC.Cutoff
