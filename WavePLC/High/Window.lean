module

public import WavePLC.Estimate
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

/-!
# Simultaneous points on a finite window

For arbitrary real times, including random jump times, the count on a
single time slice is at most one almost surely. We partition the time axis,
not the full space of marks. This distinction matters for the square formula.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

def clockTime (a : Mark d) : ℝ := a.1.1

theorem measurable_clockTime (d : ℕ) : Measurable (clockTime (d := d)) :=
  measurable_fst.fst

structure Window (ξ : Noise d P) (W : Set (Mark d)) : Prop where
  meas : MeasurableSet W
  pos : ∀ a ∈ W, 0 < clockTime a
  upper : ∃ T : ℝ, ∀ a ∈ W, clockTime a ≤ T
  fin : ξ.intensity W ≠ ∞

namespace Window

theorem sample_fin (h : Window ξ W) : ∀ᵐ ω ∂P, ξ.N ω W ≠ ∞ := by
  filter_upwards [ξ.ae_nat_count h.meas h.pos h.fin] with ω hω
  obtain ⟨k,hk⟩ := hω
  exact hk.trans_ne (ENNReal.natCast_ne_top k)

theorem diffuse (ξ : Noise d P) (W : Set (Mark d)) (t : ℝ) :
    (ξ.intensity.restrict W) {a | clockTime a = t} = 0 := by
  let _ := ξ.sigmaFinite
  refine bot_unique ((Measure.restrict_le_self _).trans ?_)
  have he : {a : Mark d | clockTime a = t} =
      ({t} ×ˢ (univ : Set (Space d))) ×ˢ (univ : Set ℝ) := by
    ext a
    simp [clockTime]
  rw [he,Noise.intensity,Measure.prod_prod,base,Measure.prod_prod,measure_singleton,
    zero_mul,zero_mul]
  exact le_rfl

private theorem cells (h : Window ξ W) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ (k : ℕ) (C : Fin k → Set (Mark d)),
    (∀ i, MeasurableSet (C i)) ∧ Pairwise (Function.onFun Disjoint C) ∧
    (∀ i, C i ⊆ W) ∧ (∀ i, ξ.intensity (C i) ≤ ε) ∧
    ∀ t, (∃ a ∈ W, clockTime a = t) → ∃ i, W ∩ {a | clockTime a = t} ⊆ C i := by
  classical
  let _ : IsFiniteMeasure (ξ.intensity.restrict W) := isFiniteMeasure_restrict.mpr h.fin
  let μ := (ξ.intensity.restrict W).map clockTime
  have hsmall (t : ℝ) : μ {t} < ε := by
    unfold μ
    rw [Measure.map_apply (measurable_clockTime d)
      (measurableSet_singleton t)]
    exact (diffuse ξ W t).trans_lt he
  obtain ⟨T,hT⟩ := h.upper
  choose U hu ho hs using fun t => Set.exists_isOpen_lt_of_lt {t} ε (hsmall t)
  obtain ⟨s,hc⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).elim_finite_subcover U ho
    (fun t _ => mem_iUnion.mpr ⟨t,hu t (mem_singleton _)⟩)
  let e := Fintype.equivFin (↥s)
  let A := fun i => U (e.symm i).val
  let V := disjointed A
  have hm (i) : MeasurableSet (V i) := by
    rw [show V i = disjointed A i from rfl,disjointed_apply,Finset.sup_eq_iSup]
    exact (ho _).measurableSet.diff ((Finset.Iio i).measurableSet_biUnion fun j _ =>
      (ho _).measurableSet)
  refine ⟨_, fun i => clockTime ⁻¹' V i ∩ W,
    fun i => ((hm i).preimage (measurable_clockTime _)).inter h.meas, ?_,
    fun i => inter_subset_right, ?_, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp
      (disjoint_disjointed A hij) ha.1 hb.1
  · intro i
    rw [← Measure.restrict_apply' h.meas,← Measure.map_apply (measurable_clockTime _) (hm i)]
    exact (measure_mono (disjointed_subset A i)).trans (hs _).le
  · rintro t ⟨a,ha,rfl⟩
    obtain ⟨u,hu',hu''⟩ := mem_iUnion₂.mp (hc ⟨(h.pos a ha).le,hT a ha⟩)
    have hv : clockTime a ∈ ⋃ i, V i := by
      unfold V
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨e ⟨u,hu'⟩,by simpa [A] using hu''⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact ⟨i, fun b hb => ⟨show clockTime b ∈ V i by rw [show clockTime b = _ from hb.2]; exact hi,
      hb.1⟩⟩

theorem simple_times (h : Window ξ W) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, ((ξ.N ω).restrict W) {a | clockTime a = t} ≤ 1 := by
  rw [ae_iff]
  apply bot_unique
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  rw [bot_eq_zero,zero_add]
  let ε := (δ:ℝ≥0∞) / ξ.intensity W
  obtain ⟨k,C,hm,hd,hsub,hc,hcover⟩ := h.cells
    (ENNReal.div_pos (by exact_mod_cast hδ.ne') h.fin : 0 < ε)
  have hbad : {ω | ¬∀ t : ℝ, ((ξ.N ω).restrict W) {a | clockTime a = t} ≤ 1} ⊆
      ⋃ i, {ω | 1 < ξ.N ω (C i)} := by
    intro ω hw
    obtain ⟨t,ht⟩ := not_forall.mp hw
    rw [Measure.restrict_apply' h.meas,inter_comm] at ht
    have hne : (W ∩ {a | clockTime a = t}).Nonempty := by
      by_contra hem
      rw [not_nonempty_iff_eq_empty.mp hem,measure_empty] at ht
      exact ht zero_le
    obtain ⟨a,ha,hat⟩ := hne
    obtain ⟨i,hi⟩ := hcover t ⟨a,ha,hat⟩
    exact mem_iUnion.mpr ⟨i,(lt_of_not_ge ht).trans_le (measure_mono hi)⟩
  refine (measure_mono hbad).trans ((measure_iUnion_fintype_le P _).trans ?_)
  calc
    _ ≤ ∑ i, ε * ξ.intensity (C i) := by
      apply Finset.sum_le_sum
      intro i _
      refine (ξ.collision_probability (hm i)
        (ne_top_of_le_ne_top h.fin (measure_mono (hsub i)))).trans ?_
      rw [pow_two]
      exact mul_le_mul_left (hc i) _
    _ = ε * ξ.intensity (⋃ i, C i) := by rw [measure_iUnion hd hm,tsum_fintype,Finset.mul_sum]
    _ ≤ ε * ξ.intensity W := mul_le_mul_right (measure_mono (iUnion_subset hsub)) _
    _ ≤ δ := ENNReal.mul_le_of_le_div le_rfl

end Window
end WavePLC.High
