module

public import WavePLC.Cutoff.Exhaustion
public import WavePLC.Dimensions

@[expose] public section

/-!
# The construction in Section 3

Starting from any family of fixed-level restricted solutions, paste in
time, then exhaust space. This gives the same modification as iteration
with the full noise. In one dimension the same family has all the required
higher moments.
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
variable {X : Domain d → ℕ → RF d Ω}

/-- A family indexed by the observation set and by the level N = j + 1. -/
def Family (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T p : ℝ) (X : Domain d → ℕ → RF d Ω) :=
  ∀ D j, Truncated ξ K w σ T p D (j+1) (X D j)

def localField (ξ : Noise d P) (T : ℝ) (X : Domain d → ℕ → RF d Ω) (D : Domain d) :=
  paste (levels ξ D T) (X D)

def fullField (ξ : Noise d P) (T : ℝ) (X : Domain d → ℕ → RF d Ω) :=
  assemble (localField ξ T X)

theorem family_exists (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ X, Family ξ K w σ T p X :=
  Classical.axiomOfChoice (truncated_family h hb hw hl)

theorem Family.construct (hX : Family ξ K w σ T p X)
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) :
    IsMildSolution ξ K w σ T (fullField ξ T X) ∧
    InCones ξ T p (fullField ξ T X) ∧
    (∀ D : Domain d,
      IsRestricted ξ K w σ T D (localField ξ T X D) ∧
      RestrictedClass ξ T p D (localField ξ T X D) ∧
      (∀ a ∈ D.cone T, atPoint (fullField ξ T X) a =ᵐ[P] atPoint (localField ξ T X D) a) ∧
      ∀ j a, a.1 ∈ Icc 0 T →
        atPoint (localField ξ T X D) a =ᵐ[P.restrict (before (levels ξ D T j) a.1)]
          atPoint (X D j) a) ∧
    ∀ v, IsMildSolution ξ K w σ T v → InClass ξ T p v →
      Modification P T (fullField ξ T X) v := by
  have he := standard_estimates h hb
  have hY := fun D => paste_restricted (hX D) h hb hw hl
  have hu := assemble_solves h hb hl hY
  have hc := assemble_class he hl hY
  exact ⟨hu,hc,fun D => ⟨(hY D).1,(hY D).2,fun _ ha => assemble_agrees he hl hY ha,
    fun j _ ht => paste_agrees (hX D) h hb hw hl ht j⟩,
      fun _ hv => unique_in_class he hl hu hv hc.inClass⟩

section Line

variable {Z : Noise 1 P} {f : Point 1 → ℝ} {Y : Domain 1 → ℕ → RF 1 Ω}

theorem family_one (Z : Noise 1 P) (hw : FreeWave T f) (hl : LipschitzWith L σ) :
    ∃ Y, ∀ p : ℝ, 2 ≤ p → Family Z waveOne f σ T p Y := by
  have hc (D : Domain 1) (j : ℕ) :
      ∃ v, ∀ p : ℝ, 2 ≤ p → Truncated Z waveOne f σ T p D (j+1) v := by
    obtain ⟨u,hu,hm,_⟩ := spa_3_1a (trim Z (j+1)) hw hl
    obtain ⟨v,hv,hb,_,_⟩ := spa_3_2_one hw hl hu (hm 2 le_rfl) D
    exact ⟨v,fun _ hp => ⟨hv,(local_iff_restricted Z D (Nat.succ_pos j)).mpr (hb _ hp)⟩⟩
  choose Y hy using hc
  exact ⟨Y,fun _ hp D j => hy D j _ hp⟩

theorem Family.moments_one (hY : ∀ p : ℝ, 2 ≤ p → Family Z waveOne f σ T p Y)
    (hw : FreeWave T f) (hl : LipschitzWith L σ) (hp : 2 ≤ p) :
    InCones Z T p (fullField Z T Y) ∧
    ∀ D, RestrictedClass Z T p D (localField Z T Y D) := by
  have hs := smallJumps_two Z
  obtain ⟨_,_,hh,_⟩ := (hY 2 le_rfl).construct hs (waveOne_bound hs.pos T) hw hl
  have hc (D : Domain 1) : RestrictedClass Z T p D (localField Z T Y D) := by
    rintro (_|j) hn R hR
    · omega
    obtain ⟨M,hM,hb⟩ := (hY p hp D j).moments R hR
    refine ⟨M,hM,fun a ha => ?_⟩
    exact (cost_congr ((hh D).2.2.2 j a ha.1)).le.trans
      ((setLIntegral_le_lintegral _ _).trans (hb a ha))
  refine ⟨fun D n hn => ?_,hc⟩
  obtain ⟨M,hM,hb⟩ := (hc D).cone D hn
  refine ⟨M,hM,fun a ha => ?_⟩
  exact (cost_congr (ae_restrict_of_ae ((hh D).2.2.1 a ha))).le.trans (hb a ha)

end Line
end WavePLC.Cutoff
