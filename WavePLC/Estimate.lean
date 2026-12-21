module

public import WavePLC.Energy

@[expose] public section

/-!
# A moment bound before any earlier stopping time

The argument uses the agreement estimate of LevyIntegration. We cut marks in
the integrand used to *estimate* the integral. The solution equation always
uses the original noise. The same bound applies to the minimum of two clocks.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {a : Point d} {H : RF d Ω}

def retained (n : ℕ) (H : RF d Ω) : MarkField d Ω :=
  fun ω u => H (u.1,ω) * cut n u.2

theorem retained_predictable (h : ξ.Predictable H) (n : ℕ) :
    ξ.RealPredictable (retained n H) := by
  refine ⟨(h.measurable.comp (measurable_snd.fst.prodMk measurable_fst)).mul
    ((measurable_cut n).comp measurable_snd.snd), ?_⟩
  rw [← BorelSpace.measurable_eq (α := ℝ)]
  exact (h.predictable.comp measurable_fst).mul ((measurable_cut n).comp measurable_snd)

theorem retained_cost (hp : 0 < p) (hH : ξ.Predictable H)
    (hm : markMass ξ p n ≠ ∞) (hτ : IsStoppingTime ξ.F τ) :
    (∫⁻ ω, ∫⁻ u, ‖retained n (Noise.stopAt τ H) ω u‖ₑ ^ p ∂ξ.intensity ∂P) =
      markMass ξ p n * energy P τ p H := by
  let _ := ξ.sigmaFinite
  rw [energy, ← lintegral_const_mul' _ _ hm]
  apply lintegral_congr
  intro ω
  have hm' := ((retained_predictable (hH.stopAt hτ) n).path ω).eNorm.pow_const p
  rw [Noise.intensity, lintegral_prod _ hm'.aemeasurable, cost, ← lintegral_const_mul' _ _ hm]
  apply lintegral_congr
  intro y
  rw [mul_comm (markMass ξ p n)]
  exact cost_smul hp ξ.ν (Noise.stopAt τ H (y,ω)) (cut n)

/-- An output may be outside the observation region when its input is restricted. -/
structure Localized (D : Domain d) (T : ℝ) (a : Point d) (H : RF d Ω) : Prop where
  time : a.1 ∈ Icc 0 T
  causal : Causal a H
  support : ∀ ω y, y ∉ window D T → H (y,ω) = 0

omit [MeasurableSpace Ω] in
theorem Causal.localized (hc : Causal a H) (ha : a ∈ D.cone T) : Localized D T a H :=
  ⟨ha.1,hc,hc.support ha⟩

omit [MeasurableSpace Ω] in
theorem Localized.stopped (h : Localized D T a H) (τ : Clock Ω) :
    Localized D T a (Noise.stopAt τ H) := by
  refine ⟨h.time,h.causal.stopped τ,fun ω y hy => ?_⟩
  have hz := h.support ω y hy
  exact (indicator_apply_eq_self.mpr fun _ => hz).trans hz

theorem retained_agrees (ha : Localized D T a H)
    (hn : 1 ≤ n) (hle : τ ≤ tau ξ D T n) :
    ξ.Agrees H (retained n (Noise.stopAt τ H)) (before τ a.1) := by
  apply ae_of_all
  intro ω hω
  have hc := ha.causal
  let W := bigWindow D T n ∩ {u | u.1.1 < a.1}
  have hzero : ξ.N ω W = 0 :=
    (before_tau ha.time.1).mp (before_sub hle _ hω)
  have hsub : {u : Mark d | retained n (Noise.stopAt τ H) ω u ≠ H (u.1,ω) * u.2} ⊆ W := by
    intro u hu
    have hne : H (u.1,ω) ≠ 0 :=
      fun h => hu (by rw [retained,hc.on_event hω,h,zero_mul,zero_mul])
    have hbig : (n:ℝ) < |u.2| := by
      by_contra! h
      exact hu (by rw [retained,hc.on_event hω,cut,ite_eq_left h])
    have he := hc _ _ hne
    exact ⟨⟨Classical.byContradiction fun hy => hne (ha.support ω u.1 hy),hbig⟩,he.lt⟩
  exact ⟨ae_iff.mpr (measure_mono_null hsub hzero),ne_top_of_le_ne_top
    (bigWindow_fin ξ D T hn) (measure_mono (hsub.trans inter_subset_left))⟩

def driftPart (ξ : Noise d P) (p : ℝ) (n : ℕ) (H : RF d Ω) (ω : Ω) :=
  driftCoeff ξ p n * ∫ y, H (y,ω) ∂base d

theorem driftPart_meas (ξ : Noise d P) (p : ℝ) (n : ℕ) (hH : Measurable H) :
    Measurable (driftPart ξ p n H) :=
  measurable_const.mul hH.stronglyMeasurable.integral_prod_left'.measurable

theorem drift_on (h : SmallJumps ξ p) (hn : 1 ≤ n) (hc : Causal a H)
    {ω : Ω} (hω : ω ∈ before τ a.1) :
    ξ.localDrift p H (retained n (Noise.stopAt τ H)) ω =
      driftPart ξ p n (Noise.stopAt τ H) ω := by
  unfold Noise.localDrift driftPart
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [Noise.correction, retained, hc.on_event hω]
  exact drift_correct h hn _

def driftFactor (ξ : Noise d P) (D : Domain d) (T p : ℝ) (n : ℕ) :=
  ‖driftCoeff ξ p n‖ₑ ^ p * base d (window D T) ^ (max p 1 - 1)

theorem driftFactor_fin (ξ : Noise d P) (hp : 0 < p) (D : Domain d) (T : ℝ) (n : ℕ) :
    driftFactor ξ D T p n ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr (le_max_right _ _)) (window_fin D T))

theorem drift_bound (hp : 0 < p) (hd : p < 1 → driftCoeff ξ p n = 0)
    (ha : Localized D T a H) (hH : ξ.Predictable H)
    (hτ : IsStoppingTime ξ.F τ) :
    cost P p (driftPart ξ p n (Noise.stopAt τ H)) ≤
      driftFactor ξ D T p n * energy P τ p H := by
  rw [energy,← lintegral_const_mul' _ _ (driftFactor_fin ξ hp D T n)]
  apply lintegral_mono
  intro ω
  dsimp only
  by_cases h : 1 ≤ p
  · rw [driftPart,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      driftFactor,max_eq_left h,mul_assoc]
    exact mul_le_mul_right (integral_power_le h
      ((hH.stopAt hτ).measurable.comp measurable_prodMk_right) (window_meas _ _)
      ((ha.stopped τ).support ω)) _
  · simp [driftPart,hd (not_le.mp h), ENNReal.zero_rpow_of_pos hp]

/-- Keep the constant visible so that it can be shared by translated windows. -/
def MomentBound (ξ : Noise d P) (p T : ℝ) (D : Domain d) (n : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ {a : Point d} {τ : Clock Ω} {H : RF d Ω} {I : Ω → ℝ},
    Localized D T a H → IsStoppingTime ξ.F τ → τ ≤ tau ξ D T n →
    ξ.Predictable H → ξ.IsIntegral H I →
    cost (P.restrict (before τ a.1)) p I ≤ C * energy P τ p H

/-- Uniform in the output point and in the choice of the earlier clock. -/
def MomentEstimate (ξ : Noise d P) (p T : ℝ) (D : Domain d) (n : ℕ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ MomentBound ξ p T D n C

/-- The same constant works for every window of the given volume. -/
def VolumeEstimate (ξ : Noise d P) (p T : ℝ) (D : Domain d) (n : ℕ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ E : Domain d,
    base d (window E T) = base d (window D T) → MomentBound ξ p T E n C

theorem VolumeEstimate.local (h : VolumeEstimate ξ p T D n) : MomentEstimate ξ p T D n := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h D rfl⟩

theorem driftFactor_eq {E : Domain d} (hv : base d (window E T) = base d (window D T)) :
    driftFactor ξ E T p n = driftFactor ξ D T p n := by
  rw [driftFactor,driftFactor,hv]

theorem combine_centered {I : Ω → ℝ} {C : ℝ≥0∞} (hp : 0 < p)
    (hd : p < 1 → driftCoeff ξ p n = 0)
    (ha : Localized D T a H) (hH : ξ.Predictable H)
    (hτ : IsStoppingTime ξ.F τ)
    (hb : cost (P.restrict (before τ a.1)) p (I - driftPart ξ p n (Noise.stopAt τ H)) ≤
      C * energy P τ p H) :
    cost (P.restrict (before τ a.1)) p I ≤
      (2 ^ p * (C + driftFactor ξ D T p n)) * energy P τ p H := by
  let J := driftPart ξ p n (Noise.stopAt τ H)
  have hj := driftPart_meas ξ p n (hH.stopAt hτ).measurable
  have h1 : cost (P.restrict (before τ a.1)) p J ≤
      driftFactor ξ D T p n * energy P τ p H :=
    (setLIntegral_le_lintegral _ _).trans (drift_bound hp hd ha hH hτ)
  rw [mul_assoc,add_mul]
  refine (cost_add_bound hp (f := I - J) hj ?_).trans (mul_le_mul_right (add_le_add hb h1) _)
  intro ω
  simpa only [sub_add_cancel,Pi.sub_apply,J] using eNorm_add_le (I ω - J ω) (J ω)

/-- The scalar Lévy integration theorem gives the estimate for 0 < p ≤ 2. -/
theorem volumeEstimate (h : SmallJumps ξ p) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) :
    VolumeEstimate ξ p T D n := by
  obtain ⟨C,hC⟩ := ξ.local_moment p h.pos h.le_two
  have hm := markMass_fin (ξ := ξ) h.pos h.finite n
  refine ⟨2 ^ p * (C * markMass ξ p n + driftFactor ξ D T p n),
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h.pos.le (by finiteness))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) hm,
        driftFactor_fin ξ h.pos D T n⟩), ?_⟩
  intro E hv a τ H I ha hτ hle hH hi
  rw [← driftFactor_eq hv]
  have he := before_meas hτ a.1
  have hr := retained_predictable (hH.stopAt hτ) n
  have hb := hC hH hi hr he (retained_agrees ha hn hle)
  rw [retained_cost h.pos hH hm hτ,← mul_assoc] at hb
  apply combine_centered h.pos (fun hp => driftCoeff_zero h hp n) ha hH hτ
  refine le_trans (le_of_eq (cost_congr ?_)) hb
  filter_upwards [ae_restrict_mem he] with ω hω
  exact congrArg (I ω - ·) (drift_on h hn ha.causal hω).symm

theorem momentEstimate (h : SmallJumps ξ p) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) :
    MomentEstimate ξ p T D n :=
  (volumeEstimate h D T hn).local

end WavePLC
