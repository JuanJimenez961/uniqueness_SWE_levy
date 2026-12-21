module

public import WavePLC.Domains
public import WavePLC.Cutoff.Representation
public import WavePLC.Initial.One
public import WavePLC.Initial.Two

@[expose] public section

/-!
# Section 3 of Jiménez (2024)

The main statements use Assumption 1, the actual free wave and the
Daniell extension of the stochastic integral. All almost sure equalities
of solutions are at each fixed observation point. No moment condition on
the large jumps occurs in the hypotheses.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {σ : ℝ → ℝ} {L : ℝ≥0} {η : ℕ → Clock Ω}

/-- The initial displacement is attained at every fixed spatial point. -/
theorem initial_value {G : ℝ → Space d → ℝ} {K : WaveKernel d}
    {u₀ v₀ : Space d → ℝ} {u : RF d Ω} (hg : GreenFormula K G) (hl : LipschitzWith L σ)
    (hu : DaniellMild ξ G (free G u₀ v₀) σ T u) (ht : 0 ≤ T) (x : Space d) :
    ∀ᵐ ω ∂P, u ((0,x),ω) = u₀ x := by
  simpa only [free_zero] using ((daniell_iff hg hl).mp hu).initial ht x

namespace SPA

section Line

variable {Z : Noise 1 P} {u₀ v₀ : Space 1 → ℝ} {u v : RF 1 Ω}

/-- Theorem 3.1(a). One solution for all finite powers p ≥ 2. -/
theorem theorem_3_1a (Z : Noise 1 P) (hT : 0 < T)
    (h₀ : DataOne u₀ v₀) (hl : LipschitzWith L σ) :
    ∃ u : RF 1 Ω,
      DaniellMild Z greenOne (free greenOne u₀ v₀) σ T u ∧
      (∀ x, ∀ᵐ ω ∂P, u ((0,x),ω) = u₀ x) ∧
      (∀ p : ℝ, 2 ≤ p → InClass Z T p u) ∧
      ∀ v, DaniellMild Z greenOne (free greenOne u₀ v₀) σ T v →
        OnDomains Z T 2 v → Modification P T u v := by
  have hw := h₀.freeWave T
  obtain ⟨Y,hY⟩ := Cutoff.family_one Z hw hl
  have hs := smallJumps_two Z
  have hu := ((hY 2 le_rfl).construct hs (waveOne_bound hs.pos T) hw hl).1
  have hb (p) (hp : 2 ≤ p) := (Cutoff.Family.moments_one hY hw hl hp).1.inClass
  have hd := (daniell_iff greenFormula_one hl).mpr hu
  exact ⟨Cutoff.fullField Z T Y,hd,initial_value greenFormula_one hl hd hT.le,hb,
    fun _ hv => unique_on_domains (estimates_two_one Z T) hl hu
      ((daniell_iff greenFormula_one hl).mp hv) (hb 2 le_rfl).domains⟩

/-- Remark 3.2. The restricted equation can be solved on the whole
slab. Agreement holds throughout the backward region of D. -/
theorem remark_3_2_one (h₀ : DataOne u₀ v₀) (hl : LipschitzWith L σ)
    (hu : DaniellMild Z greenOne (free greenOne u₀ v₀) σ T u)
    (hc : InClass Z T 2 u) (D : Domain 1) :
    ∃ v, IsRestricted Z waveOne (free greenOne u₀ v₀) σ T D v ∧
      (∀ p : ℝ, 2 ≤ p → RestrictedClass Z T p D v) ∧
      (∀ a ∈ D.cone T, atPoint u a =ᵐ[P] atPoint v a) ∧
      ∀ z, IsRestricted Z waveOne (free greenOne u₀ v₀) σ T D z →
        RestrictedClass Z T 2 D z → Modification P T v z :=
  spa_3_2_one (h₀.freeWave T) hl ((daniell_iff greenFormula_one hl).mp hu) hc D

/-- Theorem 3.3. A bound at any one power p ≥ 2 suffices for v. -/
theorem theorem_3_3_one (hp : 2 ≤ p) (hl : LipschitzWith L σ)
    (hu : DaniellMild Z greenOne (free greenOne u₀ v₀) σ T u)
    (hc : InClass Z T 2 u)
    (hv : DaniellMild Z greenOne (free greenOne u₀ v₀) σ T v)
    (hη : OtherClocks Z η)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ R : ℝ, 0 < R →
      BoundedOn P (η j) p (Icc 0 T ×ˢ closedBall 0 R) v) : Modification P T u v :=
  spa_3_3_one hp hl ((daniell_iff greenFormula_one hl).mp hu) hc
    ((daniell_iff greenFormula_one hl).mp hv) hη (OtherClass.of_pos hη hb)

end Line

section Plane

variable {Z : Noise 2 P} {u₀ v₀ : Space 2 → ℝ} {u v : RF 2 Ω}

/-- Theorem 3.1(b). Keep the power given in the hypothesis, with the
uncompensated drift condition exactly when p < 1. -/
theorem theorem_3_1b (Z : Noise 2 P) (hT : 0 < T)
    (h₀ : DataTwo u₀ v₀) (hl : LipschitzWith L σ)
    (hp : 0 < p) (hp2 : p < 2) (hm : smallMoment Z.ν p ≠ ∞)
    (hd : p < 1 → Z.b = ∫ z in {z : ℝ | |z| ≤ 1}, z ∂Z.ν) :
    ∃ u : RF 2 Ω,
      DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u ∧
      (∀ x, ∀ᵐ ω ∂P, u ((0,x),ω) = u₀ x) ∧
      InClass Z T p u ∧
      ∀ v, DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T v →
        OnDomains Z T p v → Modification P T u v := by
  have hs : SmallJumps Z p := ⟨hp,hp2.le,hm,hd⟩
  have hw := h₀.freeWave T
  have hk := waveTwo_bound hp hp2 T
  obtain ⟨Y,hY⟩ := Cutoff.family_exists hs hk hw hl
  obtain ⟨hu,hc,_,_⟩ := hY.construct hs hk hw hl
  have hb := hc.inClass
  have h := (daniell_iff greenFormula_two hl).mpr hu
  exact ⟨Cutoff.fullField Z T Y,h,initial_value greenFormula_two hl h hT.le,hb,
    fun _ hv => unique_on_domains (standard_estimates hs hk) hl hu
      ((daniell_iff greenFormula_two hl).mp hv) hb.domains⟩

/-- Theorem 3.1(b) when only the Blumenthal–Getoor index is specified.
This is an existence criterion with a choice of power. -/
theorem theorem_3_1b_index (Z : Noise 2 P) (hT : 0 < T)
    (h₀ : DataTwo u₀ v₀) (hl : LipschitzWith L σ) (h : bgIndex Z.ν < 2) :
    ∃ p : ℝ, 1 ≤ p ∧ p < 2 ∧ smallMoment Z.ν p ≠ ∞ ∧
    ∃ u : RF 2 Ω,
      DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u ∧
      (∀ x, ∀ᵐ ω ∂P, u ((0,x),ω) = u₀ x) ∧
      InClass Z T p u ∧
      ∀ v, DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T v →
        OnDomains Z T p v → Modification P T u v := by
  obtain ⟨p,hp,hp2,hs⟩ := exists_smallJumps_of_index Z h
  exact ⟨p,hp,hp2,hs.finite,theorem_3_1b Z hT h₀ hl hs.pos hp2 hs.finite hs.drift⟩

/-- Remark 3.2, for the prescribed planar power. -/
theorem remark_3_2_two (h₀ : DataTwo u₀ v₀) (hl : LipschitzWith L σ)
    (hs : SmallJumps Z p) (hp : p < 2)
    (hu : DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u)
    (hc : InClass Z T p u) (D : Domain 2) :
    ∃ v, IsRestricted Z waveTwo (free greenTwo u₀ v₀) σ T D v ∧
      RestrictedClass Z T p D v ∧
      (∀ a ∈ D.cone T, atPoint u a =ᵐ[P] atPoint v a) ∧
      ∀ z, IsRestricted Z waveTwo (free greenTwo u₀ v₀) σ T D z →
        RestrictedClass Z T p D z → Modification P T v z :=
  spa_3_2_two hs hp (h₀.freeWave T) hl ((daniell_iff greenFormula_two hl).mp hu) hc D

/-- Theorem 3.3 in dimension two. -/
theorem theorem_3_3_two (hs : SmallJumps Z p) (hp : p < 2) (hl : LipschitzWith L σ)
    (hu : DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u)
    (hc : InClass Z T p u)
    (hv : DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T v)
    (hη : OtherClocks Z η)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ R : ℝ, 0 < R →
      BoundedOn P (η j) p (Icc 0 T ×ˢ closedBall 0 R) v) : Modification P T u v :=
  spa_3_3_two hs hp hl ((daniell_iff greenFormula_two hl).mp hu) hc
    ((daniell_iff greenFormula_two hl).mp hv) hη (OtherClass.of_pos hη hb)

end Plane
end SPA
end WavePLC
