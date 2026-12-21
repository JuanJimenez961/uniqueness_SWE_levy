module

public import WavePLC.Versions

@[expose] public section

/-!
# Borel sets of input and output points

The monotone class argument needs an integrable dominating field. The next
file will remove this temporary restriction before applying the result.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {A : Set (Point d × Point d)}

private def sectionField (H : RF d Ω) (A : Set (Point d × Point d)) (a : Point d) :=
  {z : Point d × Ω | (a,z.1) ∈ A}.indicator (strictPast H a)

private theorem section_predictable (hH : ξ.Predictable H) (hA : MeasurableSet A) (a : Point d) :
    ξ.Predictable (sectionField H A a) :=
  (ξ.predictableRegion_of_measurable (hA.preimage (measurable_prodMk_left (x := a)))).indicator
    (predictable_past hH a)

private theorem section_admissible (h : ξ.admissible H) (A : Set (Point d × Point d))
    (a : Point d) : ξ.admissible (sectionField H A a) := by
  exact ξ.admissible_mono (ξ.admissible_mono (G := strictPast H a) h
    (Noise.abs_indicator_le _ _)) (Noise.abs_indicator_le _ _)

private theorem rectangle_version (hH : ξ.Predictable H) (ha : ξ.admissible H)
    {S V : Set (Point d)} (hs : MeasurableSet S) (hv : MeasurableSet V) :
    HasVersion ξ (sectionField H (S ×ˢ V)) := by
  let G : RF d Ω := (Prod.fst ⁻¹' V).indicator H
  have hg : ξ.Predictable G := (ξ.predictableRegion_of_measurable hv).indicator hH
  have hga : ξ.admissible G := ξ.admissible_mono ha (Noise.abs_indicator_le _ _)
  have he : sectionField H (S ×ˢ V) = S.indicator (strictPast G) := by
    ext a z
    by_cases h : a ∈ S
    · rw [indicator_of_mem h]
      unfold sectionField strictPast G
      rw [indicator_indicator,indicator_indicator]
      rw [inter_comm]
      simp [h]
      rfl
    · rw [indicator_of_notMem h]
      simp [sectionField,h]
  rw [he]
  exact (strictPast_version hg hga).indicator hs

private theorem union_version (hH : ξ.Predictable H) (ha : ξ.admissible H)
    {B : ℕ → Set (Point d × Point d)} (hd : Pairwise (Function.onFun Disjoint B))
    (hm : ∀ i, MeasurableSet (B i)) (hv : ∀ i, HasVersion ξ (sectionField H (B i))) :
    HasVersion ξ (sectionField H (⋃ i, B i)) := by
  let U := sectionField H (⋃ i, B i)
  let V (n : ℕ) (a : Point d) := ∑ i ∈ Finset.range n, sectionField H (B i) a
  have hV (n : ℕ) : HasVersion ξ (V n) := HasVersion.sum _ hv
  have hz (a : Point d) (z : Point d × Ω) (n : ℕ)
      (hn : ¬∃ i < n, (a,z.1) ∈ B i) : V n a z = 0 := by
    unfold V
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i hi
    unfold sectionField
    apply indicator_of_notMem
    exact fun h => hn ⟨i,Finset.mem_range.mp hi,h⟩
  have he (a : Point d) (z : Point d × Ω) (n : ℕ)
      (hn : ∃ i < n, (a,z.1) ∈ B i) : V n a z = U a z := by
    obtain ⟨i,hi,hbi⟩ := hn
    unfold V
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · unfold U sectionField
      have hall : (a,z.1) ∈ ⋃ i, B i := mem_iUnion.mpr ⟨i,hbi⟩
      simp only [indicator,mem_ofPred_eq,hbi,hall,↓reduceIte]
    · intro j _ hji
      unfold sectionField
      apply indicator_of_notMem
      exact fun hb => disjoint_left.mp (hd hji) hb hbi
  refine HasVersion.limit hV (section_predictable hH (MeasurableSet.iUnion hm))
    (section_admissible ha _) (fun a n z => ?_) (fun a z => ?_)
  · by_cases h : ∃ i < n, (a,z.1) ∈ B i
    · rw [he a z n h]
      simp [U]
    · rw [hz a z n h,sub_zero]
  · apply tendsto_const_nhds.congr'
    by_cases h : (a,z.1) ∈ ⋃ i, B i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      filter_upwards [eventually_gt_atTop i] with n hn using (he a z n ⟨i,hn,hi⟩).symm
    · apply Eventually.of_forall
      intro n
      dsimp only
      rw [hz a z n (by rintro ⟨i,_,hi⟩; exact h (mem_iUnion.mpr ⟨i,hi⟩))]
      unfold sectionField
      apply indicator_of_notMem
      exact h

private theorem section_version (hH : ξ.Predictable H) (ha : ξ.admissible H)
    (hA : MeasurableSet A) : HasVersion ξ (sectionField H A) := by
  have hp : IsPiSystem {S : Set (Point d) | MeasurableSet S} :=
    by
      intro S hs V hv _
      simp only [mem_ofPred_eq] at hs hv ⊢
      exact hs.inter hv
  induction A, hA using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm (hp.prod hp) with
  | empty =>
    rw [show sectionField H ∅ = (fun _ => 0) by ext a z; simp [sectionField]]
    exact HasVersion.zero ξ
  | basic S hS =>
    obtain ⟨U,hu,V,hv,rfl⟩ := hS
    exact rectangle_version hH ha hu hv
  | compl S _ ih =>
    have he : sectionField H Sᶜ = fun a => strictPast H a - sectionField H S a := by
      funext a
      exact indicator_compl {z : Point d × Ω | (a,z.1) ∈ S} (strictPast H a)
    rw [he]
    exact (strictPast_version hH ha).sub ih
  | iUnion B hd hm ih => exact union_version hH ha hd hm ih

/-- Integrating a real simple kernel over the strict past. -/
theorem simple_version (hH : ξ.Predictable H) (ha : ξ.admissible H)
    (K : SimpleFunc (Point d × Point d) ℝ) :
    HasVersion ξ (fun a z => K (a,z.1) * strictPast H a z) := by
  classical
  let B (c : ℝ) (a : Point d) := c • sectionField H (K ⁻¹' {c}) a
  have hb (c : ℝ) : HasVersion ξ (B c) :=
    (section_version hH ha (K.measurableSet_fiber c)).smul c
  have he : (fun a (z : Point d × Ω) => K (a,z.1) * strictPast H a z) =
      fun a => ∑ c ∈ K.range, B c a := by
    ext a z
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (K (a,z.1)) (K.mem_range_self _)]
    · simp [B,sectionField]
    · intro c _ hc
      simp [B,sectionField,Ne.symm hc]
  rw [he]
  exact HasVersion.sum K.range hb

end WavePLC
