module

public import WavePLC.Selection

@[expose] public section

/-!
# Predictable versions of parameterized integrals

A version means equality almost surely for each deterministic output point.
This file proves the closure rules and the strictly earlier time restriction.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H G : RF d Ω} {F L : Point d → RF d Ω}

/-- Predictability of the stochastic integral as a function of the output point. -/
structure HasVersion (ξ : Noise d P) (F : Point d → RF d Ω) : Prop where
  sections : ∀ a, ξ.Predictable (F a)
  version : ∃ X : RF d Ω, ξ.Predictable X ∧ ∀ a, ξ.IsIntegral (F a) (atPoint X a)

theorem integral_of_ae_eq {I J : Ω → ℝ} (h : ξ.IsIntegral H I) (he : I =ᵐ[P] J) :
    ξ.IsIntegral H J :=
  ⟨h.1,h.2.congr_right he⟩

theorem predictable_product (h : ξ.Predictable H) (g : ξ.Predictable G) :
    ξ.Predictable (fun z => H z * G z) :=
  ⟨h.measurable.mul g.measurable,h.predictable.mul g.predictable⟩

namespace HasVersion

theorem admissible (h : HasVersion ξ F) (a : Point d) : ξ.admissible (F a) := by
  obtain ⟨_,_,h⟩ := h.version
  exact (h a).1

theorem zero (ξ : Noise d P) : HasVersion ξ (fun _ => 0) :=
  ⟨fun _ => ξ.simpleField_zero.1,0,ξ.simpleField_zero.1,fun _ => ξ.isIntegral_zero⟩

theorem sub (h : HasVersion ξ F) (g : HasVersion ξ L) :
    HasVersion ξ (fun a => F a - L a) := by
  obtain ⟨X,hX,hI⟩ := h.version
  obtain ⟨Y,hY,hJ⟩ := g.version
  exact ⟨fun a => (h.sections a).sub (g.sections a),X-Y,hX.sub hY,fun a =>
    ξ.linear (h.sections a) (g.sections a) (hI a) (hJ a)⟩

theorem smul (h : HasVersion ξ F) (c : ℝ) :
    HasVersion ξ (fun a => c • F a) := by
  obtain ⟨X,hX,hI⟩ := h.version
  exact ⟨fun a => (h.sections a).smul c,c • X,hX.smul c,fun a =>
    (hI a).smul (h.sections a) c⟩

theorem sum {ι : Type*} (s : Finset ι) {B : ι → Point d → RF d Ω}
    (h : ∀ i, HasVersion ξ (B i)) : HasVersion ξ (fun a => ∑ i ∈ s, B i a) := by
  choose X hX hi using fun i => (h i).version
  refine ⟨fun a => ξ.predictable_finset_sum s (fun i => (h i).sections a),
    ∑ i ∈ s, X i,ξ.predictable_finset_sum s hX,fun a => ?_⟩
  have he : atPoint (∑ i ∈ s, X i) a = ∑ i ∈ s, atPoint (X i) a := by
    ext ω
    simp only [atPoint,Finset.sum_apply]
  rw [he]
  exact ξ.integral_finset_sum s (fun i => (h i).sections a) (fun i => hi i a)

theorem indicator {S : Set (Point d)} (hs : MeasurableSet S) (h : HasVersion ξ F) :
    HasVersion ξ (S.indicator F) := by
  obtain ⟨X,hX,hi⟩ := h.version
  refine ⟨fun a => ?_, (Prod.fst ⁻¹' S).indicator X,
    (ξ.predictableRegion_of_measurable hs).indicator hX, fun a => ?_⟩
  · by_cases ha : a ∈ S
    · rw [indicator_of_mem ha]; exact h.sections a
    · rw [indicator_of_notMem ha]; exact ξ.simpleField_zero.1
  · by_cases ha : a ∈ S
    · rw [indicator_of_mem ha, show atPoint ((Prod.fst ⁻¹' S).indicator X) a =
        atPoint X a by ext ω; exact indicator_of_mem (show (a,ω) ∈ Prod.fst ⁻¹' S from ha) X]
      exact hi a
    · rw [indicator_of_notMem ha, show atPoint ((Prod.fst ⁻¹' S).indicator X) a = 0 by
        ext ω; exact indicator_of_notMem (show (a,ω) ∉ Prod.fst ⁻¹' S from ha) X]
      exact ξ.isIntegral_zero

theorem select {B : ℕ → Point d → RF d Ω} {i : Point d → ℕ}
    (h : ∀ n, HasVersion ξ (B n)) (hi : Measurable i) :
    HasVersion ξ (fun a => B (i a) a) := by
  choose X hX hI using fun n => (h n).version
  exact ⟨fun a => (h (i a)).sections a,_,predictable_select hX hi,fun a => hI (i a) a⟩

/-- The dominating field can be chosen separately at every output point. -/
theorem limit {B : ℕ → Point d → RF d Ω} (h : ∀ n, HasVersion ξ (B n))
    (hp : ∀ a, ξ.Predictable (F a)) (ha : ∀ a, ξ.admissible (F a))
    (hb : ∀ a n z, |F a z - B n a z| ≤ |F a z|)
    (ht : ∀ a z, Tendsto (fun n => B n a z) atTop (𝓝 (F a z))) :
    HasVersion ξ F := by
  choose X hX hi using fun n => (h n).version
  choose I hI using fun a => Noise.integral_exists (hp a) (ha a)
  have hm : ∀ a, TendstoInMeasure P (fun n => atPoint (X n) a) atTop (I a) :=
    fun a => (hI a).tendsto_of_dominated (hp a) (hp a) (ha a)
      (fun n => (h n).sections a) (fun n => hi n a) (hb a) (ht a)
  obtain ⟨Y,hY,he⟩ := predictable_of_tendstoInMeasure hX hm
  exact ⟨hp,Y,hY,fun a => integral_of_ae_eq (hI a) (he a).symm⟩

end HasVersion

def strictPast (H : RF d Ω) (a : Point d) : RF d Ω :=
  {z : Point d × Ω | 0 < z.1.1 ∧ z.1.1 < a.1}.indicator H

theorem predictable_past (h : ξ.Predictable H) (a : Point d) : ξ.Predictable (strictPast H a) :=
  (ξ.predictableRegion_of_measurable
    (D := {y : Point d | y.1 ∈ Ioo 0 a.1})
    (measurableSet_Ioo.preimage measurable_fst)).indicator h

/-- A random variable measured at q, used only after q. -/
theorem predictable_after {q : ℝ≥0} {I : Ω → ℝ} (h : Measurable[ξ.F q] I) :
    ξ.Predictable (fun z => if (q:ℝ) < z.1.1 then I z.2 else 0) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst)
    ((h.mono (ξ.F.le _) le_rfl).comp measurable_snd) measurable_const, ?_⟩
  have hp : Measurable[ξ.F.predictable] (fun z : ℝ≥0 × Ω =>
      if (q:ℝ) < (z.1:ℝ) then I z.2 else 0) := by
    intro B hB
    have he : (fun z : ℝ≥0 × Ω => if (q:ℝ) < (z.1:ℝ) then I z.2 else 0) ⁻¹' B =
        Ioi q ×ˢ (I ⁻¹' B) ∪ ((Ioi q ×ˢ (univ : Set Ω))ᶜ ∩ {z | (0:ℝ) ∈ B}) := by
      ext z
      simp only [mem_preimage,mem_union,mem_inter_iff,mem_prod,mem_Ioi,mem_univ,
        mem_compl_iff,mem_ofPred_eq,NNReal.coe_lt_coe]
      split <;> grind
    rw [he]
    exact (measurableSet_predictable_Ioi_prod (h hB)).union
      ((measurableSet_predictable_Ioi_prod MeasurableSet.univ).compl.inter (MeasurableSet.const _))
  exact hp.comp measurable_fst

private def delayed (q : ℝ≥0) (H : RF d Ω) (a : Point d) :=
  if (q:ℝ) < a.1 then Noise.upTo q H else 0

private theorem delayed_version (hH : ξ.Predictable H) (ha : ξ.admissible H) (q : ℝ≥0) :
    HasVersion ξ (delayed q H) := by
  obtain ⟨I,hi⟩ := Noise.integral_exists (hH.upTo q) (ha.locally q)
  refine ⟨fun a => ?_,_,predictable_after (hi.adapted_at hH),fun a => ?_⟩
  · unfold delayed
    split
    · exact hH.upTo q
    · exact ξ.simpleField_zero.1
  · by_cases h : (q:ℝ) < a.1
    · unfold atPoint
      simpa [delayed,h] using hi
    · unfold atPoint
      simpa [delayed,h,Pi.zero_def] using ξ.isIntegral_zero

open TopologicalSpace in
theorem lag_indices (d n : ℕ) :
    ∃ i : Point d → ℕ, Measurable i ∧ ∀ a, 0 < a.1 →
      let q := denseSeq ℝ≥0 (i a)
      (q:ℝ) < a.1 ∧ a.1 - 1 / ((n:ℝ)+1) < (q:ℝ) := by
  classical
  let B (a : Point d) (j : ℕ) := a.1 ≤ 0 ∨
    ((denseSeq ℝ≥0 j):ℝ) < a.1 ∧ a.1 - 1 / ((n:ℝ)+1) < ((denseSeq ℝ≥0 j):ℝ)
  have hh (a : Point d) : ∃ j, B a j := by
    by_cases h : a.1 ≤ 0
    · exact ⟨0,Or.inl h⟩
    have ht := lt_of_not_ge h
    let s := max 0 (a.1 - 1 / ((n:ℝ)+1))
    have hs : s < a.1 := max_lt ht (sub_lt_self _ (by positivity))
    have hst : s.toNNReal < a.1.toNNReal :=
      (Real.toNNReal_lt_iff_lt_coe (le_max_left _ _)).mpr (by
        rw [Real.coe_toNNReal _ ht.le]; exact hs)
    obtain ⟨q,⟨j,rfl⟩,h1,h2⟩ := (show Dense (range (denseSeq ℝ≥0)) from denseRange_denseSeq ℝ≥0).exists_between hst
    exact ⟨j,Or.inr ⟨by simpa [Real.coe_toNNReal _ ht.le] using NNReal.coe_lt_coe.mpr h2,
      (le_max_right _ _).trans_lt ((Real.toNNReal_lt_iff_lt_coe (le_max_left _ _)).mp h1)⟩⟩
  have hm (j : ℕ) : MeasurableSet {a | B a j} :=
    (measurableSet_le measurable_fst measurable_const).union
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt (measurable_fst.sub measurable_const) measurable_const))
  exact ⟨_,measurable_find hh hm,fun a ha => (Nat.find_spec (hh a)).resolve_left ha.not_ge⟩

/-- A predictable choice of the integral on the open time interval (0,t). -/
theorem strictPast_version (hH : ξ.Predictable H) (ha : ξ.admissible H) :
    HasVersion ξ (strictPast H) := by
  choose i hi hlag using lag_indices d
  let q := fun n a => TopologicalSpace.denseSeq ℝ≥0 (i n a)
  let B := fun n a => delayed (q n a) H a
  have hv (n : ℕ) : HasVersion ξ (B n) :=
    HasVersion.select (fun j => delayed_version hH ha (TopologicalSpace.denseSeq ℝ≥0 j)) (hi n)
  have hs (a : Point d) : ξ.admissible (strictPast H a) :=
    ξ.admissible_mono ha (Noise.abs_indicator_le _ _)
  have he (a : Point d) (n : ℕ) (z : Point d × Ω) :
      B n a z = 0 ∨ B n a z = strictPast H a z := by
    by_cases h : (q n a:ℝ) < a.1
    · by_cases hz : 0 < z.1.1 ∧ z.1.1 ≤ (q n a:ℝ)
      · right
        have h' := hz.2.trans_lt h
        simp [B,delayed,h,Noise.upTo,strictPast,hz,h']
      · left
        simp [B,delayed,h,Noise.upTo,hz]
    · exact Or.inl (by simp [B,delayed,h])
  refine HasVersion.limit hv (predictable_past hH) hs (fun a n z => ?_) (fun a z => ?_)
  · rcases he a n z with h | h <;> simp [h]
  · apply tendsto_const_nhds.congr'
    by_cases hz : 0 < z.1.1 ∧ z.1.1 < a.1
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.mpr hz.2))] with n hn
      have hq : (q n a:ℝ) < a.1 ∧ a.1 - 1 / ((n:ℝ)+1) < (q n a:ℝ) :=
        hlag n a (hz.1.trans hz.2)
      have hl : z.1.1 ≤ (q n a:ℝ) := by linarith
      simp [B,delayed,hq.1,Noise.upTo,strictPast,hz.1,hz.2,hl]
    · exact Eventually.of_forall fun n => (he a n z).elim
        (fun h => by simp [h,strictPast,hz]) Eq.symm

end WavePLC
