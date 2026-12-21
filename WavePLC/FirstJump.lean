module

public import WavePLC.High.Window

@[expose] public section

/-!
# What happens at the first deleted jump

On a finite window the count through a time t is zero exactly when t is
strictly before the first jump. This statement holds simultaneously at
all times. For the count strictly before t the event is instead t ≤ τ.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

open High
variable {W : Set (Mark d)}

theorem big_window (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) :
    Window ξ (bigWindow D T n) :=
  ⟨bigWindow_meas D T n,fun _ h => h.1.1.1,⟨T,fun _ h => h.1.1.2⟩,bigWindow_fin ξ D T hn⟩

/-- Attainment at a finite first time uses finiteness of the window. -/
theorem first_strict_iff (h : Window ξ W) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < first ξ W ω ↔
      ξ.N ω (W ∩ {a | a.1.1 ≤ (t:ℝ)}) = 0 := by
  filter_upwards [h.sample_fin,ξ.ae_null_of_lt_one] with ω hf hz
  intro t
  constructor
  · intro ht
    by_contra hn
    exact ht.not_ge (sInf_le (show (t : WithTop ℝ≥0) ∈ _ from ⟨t,rfl,pos_of_ne_zero hn⟩))
  intro ht
  let r := fun i : ℕ => (t:ℝ) + 1 / ((i:ℝ)+1)
  let U := fun i => W ∩ {a | a.1.1 ≤ r i}
  have hr (i : ℕ) : (t:ℝ) < r i := lt_add_of_pos_right _ (by positivity)
  have hu (i) : MeasurableSet (U i) := h.meas.inter
    (measurableSet_le measurable_fst.fst measurable_const)
  have ha : Antitone U := by
    intro i j hij z hZ
    exact ⟨hZ.1,le_trans (show z.1.1 ≤ r j from hZ.2)
      (add_le_add_right (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hij) _)) _)⟩
  have he : (⋂ i, U i) = W ∩ {a | a.1.1 ≤ (t:ℝ)} := by
    ext z
    constructor
    · intro hx
      refine ⟨(mem_iInter.mp hx 0).1,?_⟩
      have htend : Tendsto r atTop (𝓝 (t:ℝ)) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (t:ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact ge_of_tendsto' htend (fun i => (mem_iInter.mp hx i).2)
    · intro hx
      exact mem_iInter.mpr fun i => ⟨hx.1,le_trans hx.2 (hr i).le⟩
  have hl := tendsto_measure_iInter_atTop (μ := ξ.N ω) (fun i => (hu i).nullMeasurableSet)
    ha ⟨0,ne_top_of_le_ne_top hf (measure_mono inter_subset_left)⟩
  rw [he,ht] at hl
  obtain ⟨i,hi⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  let q : ℝ≥0 := ⟨r i,t.coe_nonneg.trans (hr i).le⟩
  have hq : t < q := NNReal.coe_lt_coe.mp (hr i)
  exact (WithTop.coe_lt_coe.mpr hq).trans_le ((before_first_iff ξ h.pos ω q).mpr
    (measure_mono_null (inter_subset_inter_right _ (fun a ha => le_of_lt (show a.1.1 < r i from ha))) (hz (U i) hi)))

theorem first_at_jump (h : Window ξ W) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, first ξ W ω = (t : WithTop ℝ≥0) →
      0 < ξ.N ω (W ∩ {a | a.1.1 = (t:ℝ)}) := by
  filter_upwards [first_strict_iff h] with ω hw
  intro t ht
  have h₀ := (before_first_iff ξ h.pos ω t).mp ht.ge
  apply pos_of_ne_zero
  intro hz
  apply (lt_irrefl (t : WithTop ℝ≥0))
  exact ((hw t).mpr (measure_mono_null (fun _ h => (lt_or_eq_of_le h.2).imp
    (fun hx => ⟨h.1,hx⟩) (fun hx => ⟨h.1,hx⟩)) (measure_union_null h₀ hz))).trans_le ht.le

/-- The exceptional event at a deterministic time has probability zero. -/
theorem first_no_atom (h : Window ξ W) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, first ξ W ω ≠ (t : WithTop ℝ≥0) := by
  let A : Set (Mark d) := {a | a.1.1 = (t:ℝ)}
  have hm : MeasurableSet A := measurableSet_eq_fun measurable_fst.fst measurable_const
  have hz : ξ.intensity (W ∩ A) = 0 := by
    rw [inter_comm,← Measure.restrict_apply hm]
    exact Window.diffuse ξ W t
  filter_upwards [first_at_jump h,ξ.zero_count (h.meas.inter hm)
    (fun a ha => h.pos a ha.1) hz] with ω hw hω
  exact fun he => (hw t he).ne' hω

theorem tau_no_atom (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) (t : ℝ≥0) :
    P {ω | tau ξ D T n ω = (t : WithTop ℝ≥0)} = 0 := by
  simpa [ae_iff,tau] using first_no_atom (big_window ξ D T hn) t

theorem tau_pos (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, 0 < tau ξ D T n ω := by
  filter_upwards [first_no_atom (big_window ξ D T hn) 0] with ω hw
  exact lt_of_le_of_ne bot_le (Ne.symm hw)

/-- Survival probability of the cone clock, including the horizon T. -/
theorem tau_survival (ξ : Noise d P) (D : Domain d) (hn : 1 ≤ n)
    {t : ℝ≥0} (ht : (t:ℝ) ≤ T) :
    P {ω | (t : WithTop ℝ≥0) < tau ξ D T n ω} =
      ENNReal.ofReal (Real.exp (-((t:ℝ) * volume.real (D.footprint T) * ξ.ν.real (large n)))) := by
  let _ := ξ.isProbability
  let _ := ξ.sigmaFinite
  let U := bigWindow D T n ∩ {a | a.1.1 ≤ (t:ℝ)}
  have hm : MeasurableSet U := (bigWindow_meas D T n).inter
    (measurableSet_le measurable_fst.fst measurable_const)
  have hf : ξ.intensity U ≠ ∞ := ne_top_of_le_ne_top (bigWindow_fin ξ D T hn)
    (measure_mono inter_subset_left)
  have he : {ω | (t : WithTop ℝ≥0) < tau ξ D T n ω} =ᵐ[P] {ω | ξ.N ω U = 0} := by
    filter_upwards [first_strict_iff (big_window ξ D T hn)] with ω hw
    exact hw t
  have hu : U = (Ioc 0 (t:ℝ) ×ˢ D.footprint T) ×ˢ large n := by
    ext a
    change (((0 < a.1.1 ∧ a.1.1 ≤ T) ∧ a.1.2 ∈ D.footprint T) ∧ a.2 ∈ large n) ∧
      a.1.1 ≤ (t:ℝ) ↔ ((0 < a.1.1 ∧ a.1.1 ≤ (t:ℝ)) ∧ a.1.2 ∈ D.footprint T) ∧ a.2 ∈ large n
    grind
  have hv : (ξ.intensity U).toReal =
      (t:ℝ) * volume.real (D.footprint T) * ξ.ν.real (large n) := by
    rw [hu,Noise.intensity,Measure.prod_prod,base,Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self,
      Real.volume_Ioc,sub_zero,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal t.coe_nonneg]
    rfl
  rw [measure_congr he,← hv]
  simpa [poissonMeasure_singleton,ENNReal.coe_toNNReal_eq_toReal] using
    ξ.count_law 0 MeasurableSet.univ hm (fun _ h => h.1.1.1.1) hf 0

end WavePLC
