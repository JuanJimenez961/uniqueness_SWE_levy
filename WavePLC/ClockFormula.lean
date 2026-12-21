module

public import WavePLC.FirstJump

@[expose] public section

/-!
# The clock written in Section 3

Here the infimum is explicitly over the closed horizon and the count
includes time zero. This clock agrees almost surely with the one used
in the proofs. The atom at infinity forces ties at every cutoff level
with positive probability.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}


def paperClock (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) : Clock Ω :=
  fun ω => sInf {r : WithTop ℝ≥0 | ∃ s : ℝ≥0, r = ↑s ∧ (s:ℝ) ≤ T ∧
    0 < ξ.N ω ((Icc 0 (s:ℝ) ×ˢ D.footprint T) ×ˢ large n)}

theorem tau_eq_paperClock (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) :
    tau ξ D T n =ᵐ[P] paperClock ξ D T n := by
  filter_upwards [ξ.positiveTimes] with ω hω
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨s,rfl,hs,hpos⟩
    apply sInf_le
    refine ⟨s,rfl,pos_of_ne_zero ?_⟩
    intro hz
    refine hpos.ne' (measure_mono_null (fun z h => ?_) (measure_union_null hω hz))
    rcases le_or_gt z.1.1 0 with h0 | h0
    · exact Or.inl h0
    · exact Or.inr ⟨⟨⟨⟨h0,h.1.1.2.trans hs⟩,h.1.2⟩,h.2⟩,h.1.1.2⟩
  · apply le_sInf
    rintro _ ⟨s,rfl,hpos⟩
    let r := min s T.toNNReal
    have ht : 0 ≤ T := by
      obtain ⟨z,hz⟩ := nonempty_of_measure_ne_zero hpos.ne'
      exact hz.1.1.1.1.le.trans hz.1.1.1.2
    apply le_trans (b := (r : WithTop ℝ≥0)) _ (WithTop.coe_le_coe.mpr (min_le_left _ _))
    apply sInf_le
    refine ⟨r,rfl,?_,hpos.trans_le (measure_mono ?_)⟩
    · simp [r,Real.coe_toNNReal T ht]
    · intro z hz
      refine ⟨⟨⟨hz.1.1.1.1.le,?_⟩,hz.1.1.2⟩,hz.1.2⟩
      simp only [r,NNReal.coe_min,Real.coe_toNNReal T ht]
      exact le_min hz.2 hz.1.1.1.2

theorem tau_top_iff (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) (ω : Ω) :
    tau ξ D T n ω = ⊤ ↔ ξ.N ω (bigWindow D T n) = 0 := by
  constructor
  · intro ht
    by_contra hh
    have he : tau ξ D T n ω ≤ (T.toNNReal : WithTop ℝ≥0) := by
      apply sInf_le
      refine ⟨_,rfl,(pos_of_ne_zero hh).trans_le (measure_mono ?_)⟩
      exact fun _ ha => ⟨ha,ha.1.1.2.trans (Real.le_coe_toNNReal T)⟩
    exact (WithTop.coe_lt_top _).not_ge (ht.ge.trans he)
  · intro hz
    apply top_unique
    apply le_sInf
    rintro _ ⟨_,rfl,hr⟩
    exact (hr.ne' (measure_mono_null inter_subset_left hz)).elim

theorem tau_top_law (ξ : Noise d P) (D : Domain d) (hT : 0 ≤ T) (hn : 1 ≤ n) :
    P {ω | tau ξ D T n ω = ⊤} =
      ENNReal.ofReal (Real.exp (-(T * volume.real (D.footprint T) * ξ.ν.real (large n)))) := by
  let t := T.toNNReal
  have ht : (t:ℝ) = T := Real.coe_toNNReal T hT
  have he : {ω | tau ξ D T n ω = ⊤} = {ω | (t : WithTop ℝ≥0) < tau ξ D T n ω} := by
    ext ω
    constructor
    · exact fun h => (WithTop.coe_lt_top t).trans_eq h.symm
    · intro hh
      apply (tau_top_iff _ _ _ _ _).mpr
      by_contra h
      apply (not_le_of_gt (show (t : WithTop ℝ≥0) < tau ξ D T n ω from hh))
      apply sInf_le
      refine ⟨t,rfl,(pos_of_ne_zero h).trans_le (measure_mono ?_)⟩
      exact fun _ ha => ⟨ha,ha.1.1.2.trans_eq ht.symm⟩
  rw [he,tau_survival ξ D hn ht.le,ht]

theorem tau_tie_positive (ξ : Noise d P) (D : Domain d) (hT : 0 ≤ T) (hn : 1 ≤ n) :
    0 < P {ω | tau ξ D T n ω = tau ξ D T (n+1) ω} := by
  have h : {ω | tau ξ D T n ω = ⊤} ⊆ {ω | tau ξ D T n ω = tau ξ D T (n+1) ω} :=
    fun ω hω => le_antisymm (tau_mono ξ D T (Nat.le_succ n) ω) (le_top.trans hω.ge)
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [tau_top_law ξ D hT hn]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

end WavePLC
