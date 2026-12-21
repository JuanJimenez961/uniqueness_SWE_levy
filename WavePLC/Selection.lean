module

public import WavePLC.Energy

@[expose] public section

/-!
# Predictable versions of limits in probability

The exceptional set may depend on the deterministic point. Choosing a
subsequence separately by the axiom of choice would lose predictability.
Instead its index is a Borel function of the point, found by comparing
the approximating fields with each other in probability.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

def pointLimit (X : ℕ → RF d Ω) : RF d Ω :=
  fun z => liminf (fun n => X n z) atTop

theorem predictable_limit {X : ℕ → RF d Ω} (h : ∀ n, ξ.Predictable (X n)) :
    ξ.Predictable (pointLimit X) :=
  ⟨Measurable.liminf fun n => (h n).measurable,
    Measurable.liminf fun n => (h n).predictable⟩

theorem predictable_select {X : ℕ → RF d Ω} {k : Point d → ℕ}
    (h : ∀ n, ξ.Predictable (X n)) (hk : Measurable k) :
    ξ.Predictable (fun z => X (k z.1) z) := by
  have hm : Measurable fun q : (Point d × Ω) × ℕ => X q.2 q.1 :=
    measurable_from_prod_countable_left fun n => (h n).measurable
  refine ⟨hm.comp (measurable_id.prodMk (hk.comp measurable_fst)), ?_⟩
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  rw [← BorelSpace.measurable_eq]
  have ha : Measurable fun q : ((ℝ≥0 × Ω) × Space d) × ℕ =>
      X q.2 (((q.1.1.1 : ℝ),q.1.2),q.1.1.2) := by
    apply measurable_from_prod_countable_left
    intro n
    have ha := (h n).predictable
    rw [← BorelSpace.measurable_eq] at ha
    exact ha
  exact ha.comp (measurable_id.prodMk (hk.comp
    ((measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst)).prodMk
      measurable_snd)))

private def eps (k : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ k

private theorem eps_sum (k : ℕ) : eps (k+1) + eps (k+1) = eps k := by
  rw [eps,eps,pow_succ,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]

private def apart (k : ℕ) (X Y : Ω → ℝ) := {ω | eps k ≤ edist (X ω) (Y ω)}

private theorem apart_triangle {k : ℕ} {X Y Z : Ω → ℝ}
    (h : P (apart (k+1) X Y) ≤ eps (k+1)) (g : P (apart (k+1) Y Z) ≤ eps (k+1)) :
    P (apart k X Z) ≤ eps k := by
  have hs : apart k X Z ⊆ apart (k+1) X Y ∪ apart (k+1) Y Z := by
    intro ω hw
    by_contra hh
    have h1 := lt_of_not_ge (show ¬eps (k+1) ≤ edist (X ω) (Y ω) from
      fun h' => hh (Or.inl h'))
    have h2 := lt_of_not_ge (show ¬eps (k+1) ≤ edist (Y ω) (Z ω) from
      fun h' => hh (Or.inr h'))
    exact (not_lt_of_ge hw) ((edist_triangle _ (Y ω) _).trans_lt
      ((ENNReal.add_lt_add h1 h2).trans_eq (eps_sum k)))
  exact (measure_mono hs).trans
    ((measure_union_le _ _).trans ((add_le_add h g).trans_eq (eps_sum k)))

private theorem index_exists {X : ℕ → RF d Ω} (hX : ∀ n, Measurable (X n))
    {Y : Point d → Ω → ℝ} (hY : ∀ a, TendstoInMeasure P (fun n => atPoint (X n) a) atTop (Y a))
    [SFinite P] (k : ℕ) :
    ∃ i : Point d → ℕ, Measurable i ∧ ∀ a, P (apart k (atPoint (X (i a)) a) (Y a)) ≤ eps k := by
  classical
  let B (a : Point d) (N : ℕ) := ∀ m ≥ N,
    P (apart (k+1) (atPoint (X N) a) (atPoint (X m) a)) ≤ eps (k+1)
  have hex (a : Point d) : ∃ N, B a N := by
    obtain ⟨N,hN⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (hY a) (k+2)
    refine ⟨N,fun m hm => apart_triangle (Y := Y a) (hN N le_rfl) ?_⟩
    have he : apart (k+2) (Y a) (atPoint (X m) a) = apart (k+2) (atPoint (X m) a) (Y a) := by
      ext ω
      simp [apart,edist_comm]
    rw [he]
    exact hN _ hm
  have hm (N : ℕ) : MeasurableSet {a | B a N} := by
    unfold B
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro m
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_le (measurable_measure_prodMk_left (ν := P)
      (measurableSet_le (measurable_const (a := eps (k+1)))
        ((hX N).edist (hX m)))) measurable_const
  refine ⟨fun a => Nat.find (hex a), measurable_find hex hm, fun a => ?_⟩
  obtain ⟨m,hm'⟩ := ExistsSeqTendstoAe.exists_nat_measure_lt_two_inv (hY a) (k+1)
  let M := max (Nat.find (hex a)) m
  exact apart_triangle (Nat.find_spec (hex a) M (le_max_left _ _)) (hm' M (le_max_right _ _))

/-- A pointwise-in-parameter limit in probability has a predictable version. -/
theorem predictable_of_tendstoInMeasure {X : ℕ → RF d Ω} (hX : ∀ n, ξ.Predictable (X n))
    {Y : Point d → Ω → ℝ} (hY : ∀ a, TendstoInMeasure P (fun n => atPoint (X n) a) atTop (Y a)) :
    ∃ Z : RF d Ω, ξ.Predictable Z ∧ ∀ a, atPoint Z a =ᵐ[P] Y a := by
  let _ := ξ.isProbability
  choose i hi hb using index_exists (fun n => (hX n).measurable) hY
  let U : ℕ → RF d Ω := fun n z => X (i n z.1) z
  refine ⟨pointLimit U,predictable_limit fun n => predictable_select hX (hi n),fun a => ?_⟩
  have hs : ∑' n, P (apart n (atPoint (U n) a) (Y a)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun n => hb n a))
    simp [eps,ENNReal.tsum_geometric,ENNReal.one_sub_inv_two]
  have he : Tendsto eps atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  filter_upwards [ae_eventually_notMem hs] with ω hω
  have ht : Tendsto (fun n => atPoint (U n) a ω) atTop (𝓝 (Y a ω)) := by
    apply EMetric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε),hω] with n hn hn'
    exact lt_trans (lt_of_not_ge hn') hn
  exact ht.liminf_eq

end WavePLC
