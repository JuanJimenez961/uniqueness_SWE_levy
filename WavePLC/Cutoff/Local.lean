module

public import WavePLC.Cutoff.Paste

@[expose] public section

/-!
# The local solution obtained by pasting

For each D, the pasted field solves the restricted equation on the whole
time slab. On each stopped interval it inherits an ordinary moment bound
from one fixed cutoff. We verify integrability before identifying the value
of the convolution.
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
variable {X : ℕ → RF d Ω}

theorem paste_class (hX : ∀ j, Truncated ξ K w σ T p D (j+1) (X j))
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) :
    RestrictedClass ξ T p D (paste (levels ξ D T) X) := by
  rintro (_|j) hn R hR
  · omega
  obtain ⟨M,hM,hbX⟩ := (hX j).moments R hR
  refine ⟨M,hM,fun a ha => ?_⟩
  have he := paste_agrees hX h hb hw hl ha.1 j
  exact (cost_congr he).le.trans ((setLIntegral_le_lintegral _ _).trans (hbX a ha))

theorem restricted_admissible (hu : ξ.Predictable u) (hc : RestrictedClass ξ T p D u)
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hl : LipschitzWith L σ)
    (ht : a.1 ∈ Icc 0 T) :
    ξ.admissible (integrand K (onCone D T (σ ∘ u)) a) := by
  let _ := ξ.isProbability
  have hH := onCone_pred D T (hu.comp hl.continuous.measurable)
  apply admissible_of_energy_at (D := D) h ht (integrand_pred K hH a) (kernel_causal _ _ _)
  intro n hn
  exact finite_energy h.pos hb hH (mem_singleton_cone ht)
    (((hc.cone (Domain.singleton a.2) hn).lipschitz h.pos hl).restrict h.pos _)
    (tau_stopping _ _ _ _)

/-- Step 1 of Theorem 3.1. This construction uses only the fixed-cutoff
solutions for D. -/
theorem paste_restricted (hX : ∀ j, Truncated ξ K w σ T p D (j+1) (X j))
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) :
    IsRestricted ξ K w σ T D (paste (levels ξ D T) X) ∧
      RestrictedClass ξ T p D (paste (levels ξ D T) X) := by
  let Y := paste (levels ξ D T) X
  have hy := predictable_paste hX
  have hc := paste_class hX h hb hw hl
  have hp := onCone_pred D T (hy.comp hl.continuous.measurable)
  obtain ⟨Z,_,hz⟩ := step_exists K hw hp (fun _ ht => restricted_admissible hy hc h hb hl ht)
  refine ⟨⟨hy,fun a ht => integral_of_ae_eq (hz a ht) ?_⟩,hc⟩
  have he : atPoint Z a =ᵐ[P] atPoint Y a := by
    refine cover_equality (tau_stopping ξ D T) (tau_cover ξ D T a.1) ?_
    rintro (_|j) hn
    · omega
    have hτ := tau_stopping ξ D T (j+1)
    obtain ⟨I,hI,hi⟩ := (hX j).at_output hl hn hτ le_rfl ht
    have hh := onCone_agree hτ hl hy ((trim_predictable ξ _ _).mp (hX j).equation.predictable)
      (hz a ht) hI (fun _ ha => paste_agrees hX h hb hw hl ha.1 j)
    refine EventuallyEq.trans ?_ (paste_agrees hX h hb hw hl ht j).symm
    filter_upwards [hh.trans hi] with ω hω
    exact sub_left_injective hω
  filter_upwards [he] with ω hω
  exact congrArg (· - w a) hω

end WavePLC.Cutoff
