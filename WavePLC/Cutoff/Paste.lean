module

public import WavePLC.Cutoff.Slab

@[expose] public section

/-!
# Pasting the cutoff solutions

Index j starts at zero and corresponds to the cutoff N = j + 1.
The indicators include time zero and the upper clock endpoint. Repeated
clock values give an empty interval and make no contribution.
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
variable {X : ℕ → RF d Ω} {η : ℕ → Clock Ω}

def through (τ : Clock Ω) (u : RF d Ω) : RF d Ω :=
  {z : Point d × Ω | z.2 ∈ before τ z.1.1}.indicator u

theorem through_pred (hτ : IsStoppingTime ξ.F τ) (hu : ξ.Predictable u) :
    ξ.Predictable (through τ u) := by
  refine ⟨hu.measurable.indicator ?_,?_⟩
  · have h : Measurable fun z : Point d × Ω => (z.1.1.toNNReal : WithTop ℝ≥0) := by
      fun_prop
    exact measurableSet_le h (hτ.measurable'.comp measurable_snd)
  · have hm : MeasurableSet[ξ.F.predictable] {z : ℝ≥0 × Ω | z.2 ∈ before τ z.1} := by
      simpa only [before,mem_ofPred_eq,Real.toNNReal_coe] using
        Noise.predictable_stochastic_interval hτ
    exact hu.predictable.indicator (hm.preimage measurable_fst)

def stage (η : ℕ → Clock Ω) (X : ℕ → RF d Ω) : ℕ → RF d Ω
  | 0 => through (η 0) (X 0)
  | j+1 => stage η X j + (through (η (j+1)) (X (j+1)) - through (η j) (X (j+1)))

def paste (η : ℕ → Clock Ω) (X : ℕ → RF d Ω) := pointLimit (stage η X)

theorem paste_pred (hη : ∀ i, IsStoppingTime ξ.F (η i)) (hX : ∀ i, ξ.Predictable (X i)) :
    ξ.Predictable (paste η X) := by
  apply predictable_limit
  intro j
  induction j with
  | zero => exact through_pred (hη _) (hX _)
  | succ j ih => exact ih.add ((through_pred (hη _) (hX _)).sub (through_pred (hη _) (hX _)))

omit [MeasurableSpace Ω] in
theorem stage_eq (hm : Monotone η) {ω : Ω} {r : ℝ}
    (h : ∀ i, ω ∈ before (η i) a.1 → X i (a,ω) = r) (j : ℕ) :
    stage η X j (a,ω) = (before (η j) a.1).indicator (fun _ => r) ω := by
  induction j with
  | zero =>
    by_cases hw : ω ∈ before (η 0) a.1
    · simp [stage,through,hw,h 0 hw]
    · simp [stage,through,hw]
  | succ j ih =>
    rw [stage,Pi.add_apply,Pi.sub_apply,ih]
    by_cases hw : ω ∈ before (η j) a.1
    · have hh := before_sub (hm (Nat.le_succ j)) a.1 hw
      simp [through,hw,hh,h (j+1) hh]
    · by_cases hh : ω ∈ before (η (j+1)) a.1
      · simp [through,hw,hh,h (j+1) hh]
      · simp [through,hw,hh]

omit [MeasurableSpace Ω] in
theorem paste_eq (hm : Monotone η) {ω : Ω} {r : ℝ}
    (h : ∀ i, ω ∈ before (η i) a.1 → X i (a,ω) = r)
    (hc : ∃ i, ω ∈ before (η i) a.1) : paste η X (a,ω) = r := by
  obtain ⟨i,hi⟩ := hc
  apply Tendsto.liminf_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [stage_eq hm h,indicator_of_mem (before_sub (hm hj) a.1 hi)]

/-- The fixed-cutoff solutions can be chosen simultaneously at all
positive integer levels. -/
theorem truncated_family (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (D : Domain d) :
    ∃ X : ℕ → RF d Ω, ∀ j, Truncated ξ K w σ T p D (j+1) (X j) := by
  exact Classical.axiomOfChoice fun j => (truncated_exists h hb hw hl D (Nat.succ_pos j)).imp
    fun _ hu => hu.1

def levels (ξ : Noise d P) (D : Domain d) (T : ℝ) (j : ℕ) := tau ξ D T (j+1)

theorem levels_mono (ξ : Noise d P) (D : Domain d) (T : ℝ) : Monotone (levels ξ D T) :=
  fun _ _ h => tau_mono ξ D T (Nat.succ_le_succ h)

theorem predictable_paste (hX : ∀ j, Truncated ξ K w σ T p D (j+1) (X j)) :
    ξ.Predictable (paste (levels ξ D T) X) :=
  paste_pred (fun _ => tau_stopping _ _ _ _) (fun j =>
    (trim_predictable ξ _ _).mp (hX j).equation.predictable)

theorem paste_agrees (hX : ∀ j, Truncated ξ K w σ T p D (j+1) (X j))
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (ht : a.1 ∈ Icc 0 T) (i : ℕ) :
    atPoint (paste (levels ξ D T) X) a =ᵐ[P.restrict (before (levels ξ D T i) a.1)]
      atPoint (X i) a := by
  let A := fun j => before (levels ξ D T j) a.1
  have he (j) : ∀ᵐ ω ∂P, ω ∈ A i → ω ∈ A j → X j (a,ω) = X i (a,ω) := by
    rcases le_total i j with hi | hj
    · have he := consistent_on_slab (hX i) (hX j) h hb hw hl (Nat.succ_pos i) (Nat.succ_le_succ hi) ht
      filter_upwards [(ae_restrict_iff' (before_meas (tau_stopping _ _ _ _) _)).mp he]
        with ω hω hwi _ using (hω hwi).symm
    · have he := consistent_on_slab (hX j) (hX i) h hb hw hl (Nat.succ_pos j) (Nat.succ_le_succ hj) ht
      filter_upwards [(ae_restrict_iff' (before_meas (tau_stopping _ _ _ _) _)).mp he]
        with ω hω _ hwj using hω hwj
  apply (ae_restrict_iff' (before_meas (tau_stopping _ _ _ _) _)).mpr
  filter_upwards [ae_all_iff.mpr he] with ω hh hi
  exact paste_eq (levels_mono ξ D T) (fun j => hh j hi) ⟨i,hi⟩

theorem paste_recovers (hu : IsMildSolution ξ K w σ T u) (hc : InCones ξ T p u)
    (hX : ∀ j, Truncated ξ K w σ T p D (j+1) (X j))
    (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (ha : a ∈ D.cone T) :
    atPoint (paste (levels ξ D T) X) a =ᵐ[P] atPoint u a := by
  refine cover_equality (η := tau ξ D T) (tau_stopping ξ D T)
    (tau_cover ξ D T a.1) ?_
  rintro (_|j) hn
  · omega
  exact (paste_agrees hX h hb hw hl ha.1 j).trans
    (agrees_with_full hu hc (hX j) h hb hw hl hn ha).symm

end WavePLC.Cutoff
