module

public import WavePLC.High.Interpolation
public import WavePLC.Restriction

@[expose] public section

/-!
# The two spatial dimensions

The same Picard sequence is used at every allowed exponent. In one
dimension, construction and uniqueness use only the stopped second moment.
For the remaining powers, first work at a power of two and then decrease
the exponent on the probability space.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {q : ℝ} {u v : RF d Ω} {η : ℕ → Clock Ω} {S : Set (Point d)}
  {σ : ℝ → ℝ} {L : ℝ≥0}

theorem BoundedOn.lower [IsProbabilityMeasure P] (h : BoundedOn P τ q S u)
    (hp : 0 < p) (hpq : p ≤ q) : BoundedOn P τ p S u := by
  obtain ⟨M,hM,h⟩ := h
  refine ⟨1+M,ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hM⟩,fun a ha => ?_⟩
  exact (High.lower_cost _ _ hp hpq).trans (add_le_add (by rw [Measure.restrict_apply_univ]; exact prob_le_one) (h a ha))

theorem InClass.lower (h : InClass ξ T q u) (hp : 0 < p) (hpq : p ≤ q) :
    InClass ξ T p u := by
  let _ := ξ.isProbability
  exact fun D n hn => (h D n hn).lower hp hpq

theorem InCones.lower (h : InCones ξ T q u) (hp : 0 < p) (hpq : p ≤ q) :
    InCones ξ T p u := by
  let _ := ξ.isProbability
  exact fun D n hn => (h D n hn).lower hp hpq

theorem OtherClass.lower [IsProbabilityMeasure P] (h : OtherClass P η T q u)
    (hp : 0 < p) (hpq : p ≤ q) : OtherClass P η T p u :=
  fun j R hR => (h j R hR).lower hp hpq

/-- It suffices to check the bounds at positive indices. -/
theorem OtherClass.of_pos (hη : OtherClocks ξ η)
    (h : ∀ j : ℕ, 1 ≤ j → ∀ R : ℝ, 0 < R →
      BoundedOn P (η j) p (Icc 0 T ×ˢ closedBall 0 R) u) :
    OtherClass P η T p u := by
  intro j R hR
  obtain ⟨M,hM,hh⟩ := h (j+1) (Nat.succ_pos j) R hR
  refine ⟨M,hM,fun a ha => ?_⟩
  have he : before (η j) a.1 ≤ᵐ[P] before (η (j+1)) a.1 := by
    filter_upwards [hη.mono] with ω hω hbefore
    exact (le_trans hbefore (hω (Nat.le_succ j)))
  exact (lintegral_mono' (Measure.restrict_mono_ae he) le_rfl).trans (hh a ha)

theorem Modification.inCones (h : Modification P T u v) (hu : InCones ξ T p u) :
    InCones ξ T p v := by
  intro D n hn
  obtain ⟨M,hM,hb⟩ := hu D n hn
  refine ⟨M,hM,fun a ha => ?_⟩
  rw [stoppedCost,← cost_congr (ae_restrict_of_ae (h a ha.1))]
  exact hb a ha

section One

variable {Z : Noise 1 P} {w : Point 1 → ℝ} {U V : RF 1 Ω} {X : ℕ → RF 1 Ω}

theorem estimates_two_one (Z : Noise 1 P) (T : ℝ) : Estimates Z waveOne T 2 :=
  standard_estimates (smallJumps_two Z) (waveOne_bound (by norm_num) T)

theorem Picard.all_moments (hx : Picard Z waveOne w σ T X) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (hp : 2 ≤ p) : InCones Z T p (pointLimit X) := by
  exact hx.limit_bounded (High.estimates_real Z T hp) hw hl

theorem one_exists (Z : Noise 1 P) (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ U : RF 1 Ω, IsMildSolution Z waveOne w σ T U ∧ ∀ p : ℝ, 2 ≤ p → InCones Z T p U := by
  have hs := smallJumps_two Z
  have hb := waveOne_bound hs.pos T
  obtain ⟨X,hx⟩ := picard_exists hs hb hw hl
  exact ⟨_,hx.solution hs hb hw hl,fun _ hp => hx.all_moments hw hl hp⟩

/-- Theorem 3.1(a). One solution has every stated moment. The second
moment alone suffices for the solution against which it is compared. -/
theorem spa_3_1a (Z : Noise 1 P) (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ U : RF 1 Ω, IsMildSolution Z waveOne w σ T U ∧
      (∀ p : ℝ, 2 ≤ p → InClass Z T p U) ∧
      ∀ V, IsMildSolution Z waveOne w σ T V → InClass Z T 2 V → Modification P T U V := by
  obtain ⟨U,hU,hb⟩ := one_exists Z hw hl
  exact ⟨U,hU,fun p hp => (hb p hp).inClass,fun _ hV =>
    unique_in_class (estimates_two_one Z T) hl hU hV (hb 2 le_rfl).inClass⟩

/-- Remark 3.2 in dimension one, simultaneously for all p ≥ 2. -/
theorem spa_3_2_one (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hU : IsMildSolution Z waveOne w σ T U) (hu : InClass Z T 2 U) (D : Domain 1) :
    ∃ V, IsRestricted Z waveOne w σ T D V ∧
      (∀ p : ℝ, 2 ≤ p → RestrictedClass Z T p D V) ∧
      (∀ a ∈ D.cone T, atPoint U a =ᵐ[P] atPoint V a) ∧
      ∀ W, IsRestricted Z waveOne w σ T D W → RestrictedClass Z T 2 D W →
        Modification P T V W := by
  obtain ⟨X,hX,hb⟩ := one_exists Z hw hl
  have he := estimates_two_one Z T
  have heq := unique_in_class he hl hX hU (hb 2 le_rfl).inClass hu
  have hc (r) (hr : 2 ≤ r) := heq.inCones (hb r hr)
  obtain ⟨V,hV,heV⟩ := restriction_exists (smallJumps_two Z) he.slice hw hl hU (hc 2 le_rfl) D
  have hv (r : ℝ) (hr : 2 ≤ r) : RestrictedClass Z T r D V := by
    let _ := Z.isProbability
    obtain ⟨k,hk⟩ := High.power_above r
    have ht := restricted_class_of_eq (High.estimates_one Z T k) hw hl
      (hc _ (High.power_ge k)) hV heV
    exact fun n hn R hR => (ht n hn R hR).lower (by linarith) hk
  exact ⟨V,hV,hv,fun a ha => ae_of_all _ fun ω => (heV a ha ω).symm,
    fun _ hW => restricted_unique he hl hV hW (hv 2 le_rfl)⟩

/-- Theorem 3.3 in dimension one. -/
theorem spa_3_3_one (hp : 2 ≤ p) (hl : LipschitzWith L σ)
    (hU : IsMildSolution Z waveOne w σ T U) (hu : InClass Z T 2 U)
    (hV : IsMildSolution Z waveOne w σ T V) (hη : OtherClocks Z η)
    (hv : OtherClass P η T p V) : Modification P T U V := by
  let _ := Z.isProbability
  exact compare_other_clocks (estimates_two_one Z T) hl hU hu hV hη
    (hv.lower (by norm_num) hp)

end One

section Two

variable {Z : Noise 2 P} {w : Point 2 → ℝ} {U V : RF 2 Ω}

/-- Theorem 3.1(b) for the specified small-jump power, including p < 1. -/
theorem spa_3_1b (h : SmallJumps Z p) (hp : p < 2)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ U : RF 2 Ω, IsMildSolution Z waveTwo w σ T U ∧ InClass Z T p U ∧
      ∀ V, IsMildSolution Z waveTwo w σ T V → InClass Z T p V → Modification P T U V := by
  obtain ⟨U,hU,hb,hu⟩ := existence_uniqueness h (waveTwo_bound h.pos hp T) hw hl
  exact ⟨U,hU,hb.inClass,hu⟩

/-- Equivalent existential hypothesis on the Lévy measure. The moment
is asserted at a witness strictly below two. -/
theorem spa_3_1b_index (h : bgIndex Z.ν < 2)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) :
    ∃ p, 1 ≤ p ∧ p < 2 ∧ SmallJumps Z p ∧
      ∃ U : RF 2 Ω, IsMildSolution Z waveTwo w σ T U ∧ InClass Z T p U ∧
        ∀ V, IsMildSolution Z waveTwo w σ T V → InClass Z T p V → Modification P T U V := by
  obtain ⟨p,hp,hp2,hs⟩ := exists_smallJumps_of_index Z h
  exact ⟨p,hp,hp2,hs,spa_3_1b hs hp2 hw hl⟩

/-- Remark 3.2 in dimension two. -/
theorem spa_3_2_two (h : SmallJumps Z p) (hp : p < 2)
    (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hU : IsMildSolution Z waveTwo w σ T U) (hu : InClass Z T p U) (D : Domain 2) :
    ∃ V, IsRestricted Z waveTwo w σ T D V ∧ RestrictedClass Z T p D V ∧
      (∀ a ∈ D.cone T, atPoint U a =ᵐ[P] atPoint V a) ∧
      ∀ W, IsRestricted Z waveTwo w σ T D W → RestrictedClass Z T p D W →
        Modification P T V W := by
  have hb := waveTwo_bound h.pos hp T
  obtain ⟨X,hX,hbX,heq⟩ := existence_uniqueness h hb hw hl
  exact past_light_cone h hb hw hl hU ((heq _ hU hu).inCones hbX) D

/-- Theorem 3.3 in dimension two. -/
theorem spa_3_3_two (h : SmallJumps Z p) (hp : p < 2) (hl : LipschitzWith L σ)
    (hU : IsMildSolution Z waveTwo w σ T U) (hu : InClass Z T p U)
    (hV : IsMildSolution Z waveTwo w σ T V) (hη : OtherClocks Z η)
    (hv : OtherClass P η T p V) : Modification P T U V :=
  compare_other_clocks (standard_estimates h (waveTwo_bound h.pos hp T)) hl hU hu hV hη hv

end Two
end WavePLC
