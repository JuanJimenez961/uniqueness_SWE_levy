module

public import WavePLC.Geometry

@[expose] public section

/-!
# Small jumps and the Blumenthal–Getoor index

The index uses a strict infimum test. A bound on the index alone need not give
integrability at the index. The statements for a specified power keep its integral.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {p q : ℝ} {ν : Measure ℝ}

def smallMoment (ν : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z : ℝ | |z| ≤ 1}, ‖z‖ₑ ^ p ∂ν

def powers (ν : Measure ℝ) := {p : ℝ | 0 < p ∧ smallMoment ν p ≠ ∞}

def bgIndex (ν : Measure ℝ) : ℝ := sInf (powers ν)

/-- The drift must vanish in the uncompensated representation when p < 1. -/
structure SmallJumps (ξ : Noise d P) (p : ℝ) : Prop where
  pos : 0 < p
  le_two : p ≤ 2
  finite : smallMoment ξ.ν p ≠ ∞
  drift : p < 1 → ξ.b = ∫ z in {z : ℝ | |z| ≤ 1}, z ∂ξ.ν

theorem smallMoment_anti (ν : Measure ℝ) (hpq : p ≤ q) :
    smallMoment ν q ≤ smallMoment ν p := by
  apply setLIntegral_mono' (measurableSet_le continuous_abs.measurable measurable_const)
  intro z hz
  exact ENNReal.rpow_le_rpow_of_exponent_ge
    (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr hz) hpq

theorem smallMoment_two (ξ : Noise d P) : smallMoment ξ.ν 2 ≠ ∞ := by
  refine ne_top_of_le_ne_top ξ.levy ?_
  refine le_trans ?_ (setLIntegral_le_lintegral {z : ℝ | |z| ≤ 1}
    (fun z => (min 1 ‖z‖ₑ) ^ (2 : ℝ)))
  apply setLIntegral_mono' (measurableSet_le continuous_abs.measurable measurable_const)
  intro z hz
  rw [min_eq_right (show ‖z‖ₑ ≤ 1 by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_one.mpr hz)]

theorem smallJumps_two (ξ : Noise d P) : SmallJumps ξ 2 :=
  ⟨by norm_num, le_rfl, smallMoment_two ξ, fun h => by norm_num at h⟩

theorem powers_bddBelow (ν : Measure ℝ) : BddBelow (powers ν) :=
  ⟨0, fun _ hp => hp.1.le⟩

theorem two_mem_powers (ξ : Noise d P) : 2 ∈ powers ξ.ν :=
  ⟨by norm_num, smallMoment_two ξ⟩

theorem bgIndex_bounds (ξ : Noise d P) : bgIndex ξ.ν ∈ Icc 0 2 :=
  ⟨le_csInf ⟨2, two_mem_powers ξ⟩ (fun _ hp => hp.1.le),
    csInf_le (powers_bddBelow _) (two_mem_powers ξ)⟩

theorem bgIndex_lt_two_iff (ξ : Noise d P) :
    bgIndex ξ.ν < 2 ↔ ∃ p : ℝ, 0 < p ∧ p < 2 ∧ smallMoment ξ.ν p ≠ ∞ := by
  constructor
  · intro h
    obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt (s := powers ξ.ν)
      ⟨2, two_mem_powers ξ⟩ h
    exact ⟨p, hp.1, hlt, hp.2⟩
  · rintro ⟨p,hp,hlt,hf⟩
    exact (csInf_le (powers_bddBelow ξ.ν) (show p ∈ powers ξ.ν from ⟨hp,hf⟩)).trans_lt hlt

/-- One can choose a power at least one, even if the original witness is smaller.
This changes the moment being asserted. The original fixed-power
theorem below always retains its drift hypothesis. -/
theorem exists_smallJumps_of_index (ξ : Noise d P) (h : bgIndex ξ.ν < 2) :
    ∃ p, 1 ≤ p ∧ p < 2 ∧ SmallJumps ξ p := by
  obtain ⟨q,_,hlt,hf⟩ := (bgIndex_lt_two_iff ξ).mp h
  have hu := max_lt (show (1:ℝ) < 2 by norm_num) hlt
  exact ⟨max 1 q, le_max_left _ _, hu, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hu.le, ne_top_of_le_ne_top hf (smallMoment_anti _ (le_max_right 1 q)),
    fun hq => (not_lt_of_ge (le_max_left _ _) hq).elim⟩

end WavePLC
