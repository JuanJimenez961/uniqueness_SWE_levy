module

public import WavePLC.Iteration

@[expose] public section

/-!
# Uniqueness and comparison with other stopping times

On Q_T(D) the entire comparison uses the same stopping time. A bound known
only on the closure of an observation set is used on a larger set first.
No common exceptional set over all space-time points is asserted.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {a : Point d} {c : ℝ} {B : ℝ≥0∞}

theorem iterated_bound_zero (hp : 0 < p) (hB : B ≠ ∞) {b : ℝ≥0∞}
    (h : ∀ j : ℕ, b ≤ ratio p ^ j * B) : b = 0 := by
  have ht := ENNReal.Tendsto.mul_const (ratio_zero hp) (Or.inr hB)
  rw [zero_mul] at ht
  exact bot_unique (ge_of_tendsto ht (Eventually.of_forall h))

theorem zero_stopped_difference (hp : 0 < p) (hu : Measurable u) (hv : Measurable v)
    (h : stoppedCost P τ p (u-v) a = 0) :
    atPoint u a =ᵐ[P.restrict (before τ a.1)] atPoint v a := by
  filter_upwards [(cost_zero_iff hp (atPoint_meas (hu.sub hv) a)).mp h] with ω hω
  exact sub_eq_zero.mp hω

theorem cone_uniqueness (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hv : IsMildSolution ξ K w σ T v)
    (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n)
    (hbu : BoundedOn P τ p (D.cone T) u) (hbv : BoundedOn P τ p (D.cone T) v)
    (ha : a ∈ D.cone T) :
    atPoint u a =ᵐ[P.restrict (before τ a.1)] atPoint v a := by
  have hs : DifferenceStep ξ K w D T p τ L (u-v) (u-v) :=
    IsStep.compare he.pos hl hu.predictable hv.predictable hu.equation hv.equation
      (fun _ _ => EventuallyEq.refl _ _) (fun _ _ => EventuallyEq.refl _ _)
  exact zero_stopped_difference he.pos hu.predictable.measurable hv.predictable.measurable
    (hs.fixed_zero he hn hτ hle (hbu.sub hbv he.pos hv.predictable.measurable) ha)

theorem cover_equality {η : ℕ → Clock Ω}
    (hm : ∀ n, IsStoppingTime ξ.F (η n))
    (hc : ∀ᵐ ω ∂P, ∃ n, 1 ≤ n ∧ ω ∈ before (η n) a.1)
    (he : ∀ n : ℕ, 1 ≤ n →
      atPoint u a =ᵐ[P.restrict (before (η n) a.1)] atPoint v a) :
    atPoint u a =ᵐ[P] atPoint v a := by
  have hh : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → ω ∈ before (η n) a.1 →
      atPoint u a ω = atPoint v a ω := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 1 ≤ n
    · exact ((ae_restrict_iff' (before_meas (hm n) _)).mp (he n hn)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hn h).elim
  filter_upwards [hc,hh] with ω hw h
  obtain ⟨n,hn,ht⟩ := hw
  exact h n hn ht

/-- The cylinder for the enlarged observation set stops no later. -/
theorem InClass.on_larger (h : InClass ξ T p u) (D : Domain d) (hT : 0 ≤ T) (hn : 1 ≤ n) :
    BoundedOn P (tau ξ (D.enlarged T hT) T n) p (D.cone T) u :=
  (h (D.enlarged T hT) n hn).mono le_rfl fun _ ha =>
    ⟨ha.1,subset_closure (D.in_footprint ha)⟩

/-- The uniqueness assertion of Theorem 3.1 under the stopped bounds on closures. -/
theorem unique_in_class (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hv : IsMildSolution ξ K w σ T v)
    (hbu : InClass ξ T p u) (hbv : InClass ξ T p v) : Modification P T u v := by
  intro a ht
  let D := Domain.singleton a.2
  have hT := ht.1.trans ht.2
  let E := D.enlarged T hT
  refine cover_equality (tau_stopping ξ E T) (tau_cover ξ E T a.1) ?_
  intro n hn
  exact cone_uniqueness he hl hu hv hn (tau_stopping _ _ _ _)
    (tau_domain ξ (D.subset_enlarged hT) T n) (hbu.on_larger D hT hn)
    (hbv.on_larger D hT hn) (mem_singleton_cone ht)

/-- Theorem 3.3. The second solution can use unrelated stopping times. -/
theorem compare_other_clocks (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hbu : InClass ξ T p u)
    (hv : IsMildSolution ξ K w σ T v) {η : ℕ → Clock Ω}
    (hη : OtherClocks ξ η) (hbv : OtherClass P η T p v) : Modification P T u v := by
  intro a ht
  let D := Domain.singleton a.2
  have hT := ht.1.trans ht.2
  let E := D.enlarged T hT
  let π := fun n ω => min (tau ξ E T n ω) (η n ω)
  have hs (n : ℕ) : IsStoppingTime ξ.F (π n) :=
    (tau_stopping ξ E T n).min (hη.stopping n)
  refine cover_equality hs ?_ ?_
  · filter_upwards [tau_escape ξ E T, hη.escape] with ω h1 h2
    obtain ⟨n,hn,hπ,hη'⟩ := ((eventually_ge_atTop 1).and
      (h1.and (h2 a.1.toNNReal))).exists
    exact ⟨n,hn,le_min (le_top.trans hπ.ge) hη'⟩
  · intro n hn
    have h1 : π n ≤ tau ξ E T n := fun ω => min_le_left _ _
    have h2 : π n ≤ η n := fun ω => min_le_right _ _
    exact cone_uniqueness he hl hu hv hn (hs n)
      (h1.trans (tau_domain ξ (D.subset_enlarged hT) T n))
      ((hbu.on_larger D hT hn).mono h1 Subset.rfl)
      ((hbv.cone D n).mono h2 Subset.rfl) (mem_singleton_cone ht)

end WavePLC
