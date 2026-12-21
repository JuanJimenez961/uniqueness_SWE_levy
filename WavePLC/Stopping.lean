module

public import WavePLC.Index

@[expose] public section

/-!
# First large jump in a bounded cylinder

The count at time zero vanishes almost surely. We use (0,T] for the cylinder.
The event t ≤ τ rules out jumps strictly before t. This is enough even at a
jump time because the wave kernel vanishes for s ≥ t.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

abbrev Clock (Ω : Type*) := Ω → WithTop ℝ≥0

def before {Ω : Type*} (τ : Clock Ω) (t : ℝ) : Set Ω :=
  {ω | (t.toNNReal : WithTop ℝ≥0) ≤ τ ω}

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {T : ℝ} {D : Domain d} {n : ℕ} {τ π : Clock Ω}

theorem before_meas (h : IsStoppingTime ξ.F τ) (t : ℝ) : MeasurableSet (before τ t) :=
  measurableSet_le measurable_const h.measurable'

omit [MeasurableSpace Ω] in
theorem before_mono {s t : ℝ} (h : s ≤ t) : before τ t ⊆ before τ s :=
  fun _ hω => (WithTop.coe_le_coe.mpr (Real.toNNReal_mono h)).trans hω

omit [MeasurableSpace Ω] in
theorem before_sub (h : τ ≤ π) (t : ℝ) : before τ t ⊆ before π t :=
  fun ω hω => le_trans hω (h ω)

def window (D : Domain d) (T : ℝ) : Set (Point d) := Ioc 0 T ×ˢ D.footprint T

theorem window_meas (D : Domain d) (T : ℝ) : MeasurableSet (window D T) :=
  measurableSet_Ioc.prod (D.footprint_closed T).measurableSet

theorem window_fin (D : Domain d) (T : ℝ) : base d (window D T) ≠ ∞ := by
  rw [window, base, Measure.prod_prod]
  refine ENNReal.mul_ne_top ?_ (D.footprint_bounded T).measure_lt_top.ne
  exact ne_top_of_le_ne_top (isCompact_Icc (a := (0:ℝ)) (b := T)).measure_lt_top.ne
    ((Measure.restrict_le_self _).trans (measure_mono Ioc_subset_Icc_self))

def large (n : ℕ) := {z : ℝ | (n : ℝ) < |z|}

theorem large_meas (n : ℕ) : MeasurableSet (large n) :=
  measurableSet_lt measurable_const continuous_abs.measurable

theorem large_fin (ξ : Noise d P) (hn : 1 ≤ n) : ξ.ν (large n) ≠ ∞ := by
  refine ne_top_of_le_ne_top ξ.levy ?_
  have h : (∫⁻ z in large n, (min 1 ‖z‖ₑ) ^ (2:ℝ) ∂ξ.ν) = ξ.ν (large n) := by
    rw [← setLIntegral_one (μ := ξ.ν) (large n)]
    apply setLIntegral_congr_fun (large_meas n)
    intro z hz
    have h1 : 1 ≤ ‖z‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.one_le_ofReal]
      exact (show 1 ≤ (n : ℝ) by exact_mod_cast hn).trans (le_of_lt hz)
    dsimp only
    rw [min_eq_left h1, ENNReal.one_rpow]
  exact h.ge.trans (setLIntegral_le_lintegral _ _)

def bigWindow (D : Domain d) (T : ℝ) (n : ℕ) := window D T ×ˢ large n

theorem bigWindow_meas (D : Domain d) (T : ℝ) (n : ℕ) : MeasurableSet (bigWindow D T n) :=
  (window_meas D T).prod (large_meas n)

theorem bigWindow_fin (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) :
    ξ.intensity (bigWindow D T n) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  rw [Noise.intensity, bigWindow, Measure.prod_prod]
  exact ENNReal.mul_ne_top (window_fin _ _) (large_fin ξ hn)

def first (ξ : Noise d P) (W : Set (Mark d)) : Clock Ω := fun ω =>
  sInf {t : WithTop ℝ≥0 | ∃ r : ℝ≥0, t = ↑r ∧
    0 < ξ.N ω (W ∩ {a | a.1.1 ≤ (r:ℝ)})}

theorem first_anti (ξ : Noise d P) {U W : Set (Mark d)} (h : U ⊆ W) :
    first ξ W ≤ first ξ U := by
  intro ω
  apply sInf_le_sInf
  rintro t ⟨r,rfl,hr⟩
  exact ⟨r,rfl,hr.trans_le (measure_mono (inter_subset_inter h (Subset.refl _)))⟩

theorem before_first_iff (ξ : Noise d P) {W : Set (Mark d)} (hW : ∀ a ∈ W, 0 < a.1.1)
    (ω : Ω) (t : ℝ≥0) :
    (t : WithTop ℝ≥0) ≤ first ξ W ω ↔ ξ.N ω (W ∩ {a | a.1.1 < (t:ℝ)}) = 0 := by
  constructor
  · intro ht
    obtain ⟨S,hc,hd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
    let A := S ∩ Iio t
    have ha : A.Countable := hc.mono inter_subset_left
    apply measure_mono_null (t := ⋃ r ∈ A, W ∩ {a | a.1.1 ≤ (r:ℝ)})
    · rintro a ⟨ha,hat⟩
      obtain ⟨r,hr,h1,h2⟩ := hd.exists_between
        ((Real.toNNReal_lt_iff_lt_coe (hW a ha).le).mpr hat)
      exact mem_iUnion₂.mpr ⟨r,⟨hr,h2⟩,ha,Real.toNNReal_le_iff_le_coe.mp h1.le⟩
    · apply (measure_biUnion_null_iff ha).mpr
      intro r hr
      by_contra h
      exact (not_le_of_gt (show r < t from hr.2)) (WithTop.coe_le_coe.mp (ht.trans (sInf_le
        (show (↑r : WithTop ℝ≥0) ∈ _ from ⟨r,rfl,pos_of_ne_zero h⟩))))
  · intro h
    apply le_sInf
    rintro _ ⟨r,rfl,hr⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hrt
    exact hr.ne' (measure_mono_null (inter_subset_inter_right _ (fun _ h' =>
      lt_of_le_of_lt h' (show (r:ℝ) < t by exact_mod_cast hrt))) h)

theorem isStoppingTime_first (ξ : Noise d P) {W : Set (Mark d)} (hm : MeasurableSet W)
    (hW : ∀ a ∈ W, 0 < a.1.1) : IsStoppingTime ξ.F (first ξ W) := by
  let _ := ξ.rightContinuous
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  have h := ξ.adapted t (W ∩ {a | a.1.1 < (t:ℝ)})
    (hm.inter (measurableSet_lt measurable_fst.fst measurable_const)) (fun _ ha => le_of_lt ha.2)
  simp_rw [← not_le, before_first_iff ξ hW]
  exact (measurableSet_eq_fun h (measurable_const (a := (0:ℝ≥0∞)))).compl

/-- The stopping times of Section 3 of the SPA paper. -/
def tau (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) : Clock Ω :=
  first ξ (bigWindow D T n)

theorem tau_stopping (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) :
    IsStoppingTime ξ.F (tau ξ D T n) :=
  isStoppingTime_first ξ (bigWindow_meas D T n) (fun _ h => h.1.1.1)

theorem tau_domain {B : Domain d} (ξ : Noise d P) (h : D.carrier ⊆ B.carrier)
    (T : ℝ) (n : ℕ) : tau ξ B T n ≤ tau ξ D T n :=
  first_anti _ (fun _ hx => ⟨⟨hx.1.1,D.footprint_mono h T hx.1.2⟩,hx.2⟩)

theorem bigWindow_anti (D : Domain d) (T : ℝ) : Antitone (bigWindow D T) :=
  fun m n h a ha => ⟨ha.1, lt_of_le_of_lt (show (m:ℝ) ≤ n by exact_mod_cast h)
    (show (n:ℝ) < |a.2| from ha.2)⟩

theorem tau_mono (ξ : Noise d P) (D : Domain d) (T : ℝ) : Monotone (tau ξ D T) :=
  fun _ _ h => first_anti ξ (bigWindow_anti D T h)

theorem before_tau {ω : Ω} {t : ℝ} (ht : 0 ≤ t) :
    ω ∈ before (tau ξ D T n) t ↔ ξ.N ω (bigWindow D T n ∩ {a | a.1.1 < t}) = 0 := by
  simpa only [before, tau, mem_ofPred_eq, Real.coe_toNNReal _ ht] using before_first_iff ξ
    (W := bigWindow D T n) (fun _ h => h.1.1.1) ω t.toNNReal

/-- A decreasing sequence of windows with empty intersection and finite
intensity from level one eventually contains no points. -/
theorem ae_eventually_empty (ξ : Noise d P) {U : ℕ → Set (Mark d)}
    (hm : ∀ n, MeasurableSet (U n)) (hp : ∀ a ∈ U 1, 0 < a.1.1)
    (hf : ξ.intensity (U 1) ≠ ∞) (hu : Antitone U) (hempty : (⋂ n, U n) = ∅) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ξ.N ω (U n) = 0 := by
  filter_upwards [ξ.ae_nat_count (hm 1) hp hf, ξ.ae_window_null_of_lt_one (hm 1) hp hf]
    with ω hw hsmall
  obtain ⟨k,hk⟩ := hw
  have hlim := tendsto_measure_iInter_atTop (μ := ξ.N ω)
    (fun n => (hm n).nullMeasurableSet) hu ⟨1,hk.trans_ne (ENNReal.natCast_ne_top k)⟩
  rw [hempty,measure_empty] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1]
    with n hn h1
  simpa only [inter_eq_left.mpr (hu h1)] using hsmall (U n) hn

theorem ae_eventually_no_big (ξ : Noise d P) (D : Domain d) (T : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ξ.N ω (bigWindow D T n) = 0 := by
  refine ae_eventually_empty ξ (bigWindow_meas D T) (fun _ h => h.1.1.1)
    (bigWindow_fin ξ D T (le_refl 1)) (bigWindow_anti D T) ?_
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨n,hn⟩ := exists_nat_gt |a.2|
  exact (not_lt_of_ge hn.le) ((mem_iInter.mp ha n).2)

/-- On a finite horizon the sequence is eventually infinite. It can have ties. -/
theorem tau_escape (ξ : Noise d P) (D : Domain d) (T : ℝ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, tau ξ D T n ω = ⊤ := by
  filter_upwards [ae_eventually_no_big ξ D T] with ω h
  filter_upwards [h] with n hn
  refine top_unique (le_sInf ?_)
  rintro _ ⟨r,rfl,hr⟩
  exact (hr.ne' (measure_mono_null inter_subset_left hn)).elim

theorem tau_cover (ξ : Noise d P) (D : Domain d) (T t : ℝ) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, 1 ≤ n ∧ ω ∈ before (tau ξ D T n) t := by
  filter_upwards [tau_escape ξ D T] with ω h
  obtain ⟨n,hn,h1⟩ := (h.and (eventually_ge_atTop 1)).exists
  exact ⟨n,h1,le_top.trans hn.ge⟩

end WavePLC
