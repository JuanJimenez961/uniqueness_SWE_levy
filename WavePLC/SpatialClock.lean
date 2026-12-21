module

public import WavePLC.Statements

@[expose] public section

/-!
# The spatial stopping times in Remark 3.4

The comparison uses the first jump above N (1 + ‖x‖^α) in all of space.
Only this application of Theorem 3.3 needs a positive large-jump moment.
For a fixed mark z, the region at level one fits in a ball of radius
|z|^(1/α). Integrating its volume gives a finite intensity on every
bounded time interval.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {q α : ℝ} {u : RF d Ω} {σ : ℝ → ℝ} {L : ℝ≥0}

def tailMoment (ν : Measure ℝ) (q : ℝ) :=
  ∫⁻ z in large 1, ‖z‖ₑ ^ q ∂ν

def spatialWindow (d : ℕ) (α : ℝ) (n : ℕ) : Set (Mark d) :=
  {a | 0 < a.1.1 ∧ (n : ℝ) * (1 + ‖a.1.2‖ ^ α) < |a.2|}

def spatial (ξ : Noise d P) (α : ℝ) (n : ℕ) : Clock Ω :=
  first ξ (spatialWindow d α n)

theorem spatialWindow_meas (d : ℕ) (α : ℝ) (n : ℕ) :
    MeasurableSet (spatialWindow d α n) :=
  (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst.fst).inter
    (measurableSet_lt (show Measurable (fun y : Mark d => (n:ℝ) * (1 + ‖y.1.2‖ ^ α)) by fun_prop)
      (continuous_abs.measurable.comp measurable_snd))

theorem spatialWindow_anti (d : ℕ) (α : ℝ) : Antitone (spatialWindow d α) := by
  intro m n h a ha
  exact ⟨ha.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (m : ℝ) ≤ n by exact_mod_cast h)
    (show 0 ≤ 1 + ‖a.1.2‖ ^ α by positivity)) ha.2⟩

theorem spatial_stopping (ξ : Noise d P) (α : ℝ) (n : ℕ) :
    IsStoppingTime ξ.F (spatial ξ α n) :=
  isStoppingTime_first ξ (spatialWindow_meas d α n) fun _ ha => ha.1

theorem spatial_mono (ξ : Noise d P) (α : ℝ) : Monotone (spatial ξ α) :=
  fun _ _ h => first_anti ξ (spatialWindow_anti d α h)

theorem spatialWindow_large {a : Mark d} (ha : a ∈ spatialWindow d α n) :
    (n : ℝ) < |a.2| :=
  lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg n)
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg a.1.2) α))) ha.2

theorem spatialWindow_ball (hα : 0 < α) {a : Mark d} (ha : a ∈ spatialWindow d α 1) :
    a.1.2 ∈ ball (0 : Space d) (|a.2| ^ α⁻¹) := by
  have hh : 1 + ‖a.1.2‖ ^ α < |a.2| := by simpa using ha.2
  rw [mem_ball_zero_iff]
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    (show ‖a.1.2‖ ^ α < |a.2| by linarith) (inv_pos.mpr hα)
  rwa [Real.rpow_rpow_inv (norm_nonneg _) hα.ne'] at h

theorem spatial_volume (hq : 0 < q) (hα : (d : ℝ) / q < α)
    {z : ℝ} (hz : z ∈ large 1) :
    volume (ball (0 : Space d) (|z| ^ α⁻¹)) ≤
      volume (ball (0 : Space d) 1) * ‖z‖ₑ ^ q := by
  have h0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  have h1 : 1 < |z| := by simpa [large] using hz
  have h2 : α⁻¹ * (d : ℝ) ≤ q := by
    rw [inv_mul_le_iff₀ h0]
    exact ((div_lt_iff₀ hq).mp hα).le
  rw [Measure.addHaar_ball_of_pos _ _
    (Real.rpow_pos_of_pos (zero_lt_one.trans h1) _),finrank_euclideanSpace_fin,
    ← Real.rpow_mul_natCast (abs_nonneg z),mul_comm,Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg z) hq.le]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le h1.le h2)) _

theorem spatial_finite (ξ : Noise d P) (hq : 0 < q) (hα : (d : ℝ) / q < α)
    (hf : tailMoment ξ.ν q ≠ ∞) (t : ℝ) :
    ξ.intensity (spatialWindow d α 1 ∩ {a | a.1.1 < t}) ≠ ∞ := by
  let _ := ξ.sigmaFinite
  let C := (volume.restrict (Ioi (0:ℝ))) (Ioc 0 t) * volume (ball (0 : Space d) 1)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (isCompact_Icc (a := (0:ℝ)) (b := t)).measure_lt_top.ne
      ((Measure.restrict_le_self _).trans (measure_mono Ioc_subset_Icc_self)))
    measure_ball_lt_top.ne
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hf) ?_
  rw [Noise.intensity,Measure.prod_apply_symm ((spatialWindow_meas d α 1).inter
    (measurableSet_lt measurable_fst.fst measurable_const)),tailMoment,
    ← lintegral_indicator (large_meas 1),← lintegral_const_mul' _ _ hC]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz : z ∈ large 1
  · rw [indicator_of_mem hz]
    refine le_trans (measure_mono (t := Ioc 0 t ×ˢ ball (0 : Space d) (|z| ^ α⁻¹)) ?_) ?_
    · intro y hy
      change (y,z) ∈ spatialWindow d α 1 ∩ {a | a.1.1 < t} at hy
      exact ⟨⟨hy.1.1,le_of_lt hy.2⟩,spatialWindow_ball (a := (y,z))
        (lt_of_le_of_lt (by positivity) hα) hy.1⟩
    · rw [base,Measure.prod_prod]
      unfold C
      rw [mul_assoc]
      exact mul_le_mul_right (spatial_volume hq hα hz) _
  · rw [indicator_of_notMem hz,mul_zero]
    apply le_of_eq
    exact measure_mono_null (t := ∅) (fun y hy => (hz (spatialWindow_large (a := (y,z)) (n := 1) (α := α) hy.1)).elim)
      measure_empty

theorem spatial_escape (ξ : Noise d P) (hq : 0 < q) (hα : (d : ℝ) / q < α)
    (hf : tailMoment ξ.ν q ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ j in atTop, (t : WithTop ℝ≥0) ≤ spatial ξ α j ω := by
  have h (k : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ j in atTop,
      ξ.N ω (spatialWindow d α j ∩ {a | a.1.1 < (k:ℝ)}) = 0 := by
    refine ae_eventually_empty ξ (fun j => (spatialWindow_meas d α j).inter
      (measurableSet_lt measurable_fst.fst measurable_const)) (fun _ ha => ha.1.1)
      (spatial_finite ξ hq hα hf _) (fun _ _ hm =>
        inter_subset_inter (spatialWindow_anti d α hm) Subset.rfl) ?_
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨j,hj⟩ := exists_nat_gt |a.2|
    exact (not_lt_of_ge hj.le) (spatialWindow_large ((mem_iInter.mp ha j).1))
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt (t:ℝ)
  filter_upwards [hω k] with j hj
  rw [spatial,before_first_iff ξ (W := spatialWindow d α j) (fun _ hz => hz.1)]
  exact measure_mono_null (inter_subset_inter_right _ (fun _ ha => lt_trans ha hk)) hj

theorem spatial_clocks (ξ : Noise d P) (hq : 0 < q) (hα : (d : ℝ) / q < α)
    (hf : tailMoment ξ.ν q ≠ ∞) : OtherClocks ξ (spatial ξ α) :=
  ⟨spatial_stopping ξ α,ae_of_all _ fun ω _ _ h => spatial_mono ξ α h ω,
    spatial_escape ξ hq hα hf⟩

/-- On a bounded footprint the spatial threshold has a deterministic
upper bound. The local comparison of clocks needs no tail moment. -/
theorem spatial_le_tau (ξ : Noise d P) (hα : 0 ≤ α) (D : Domain d) (T : ℝ) (j : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ spatial ξ α j ≤ tau ξ D T n := by
  obtain ⟨R,_,hR⟩ := (D.footprint_bounded T).exists_pos_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt ((j:ℝ) * (1 + R ^ α))
  refine ⟨n+1,Nat.succ_pos n,first_anti ξ ?_⟩
  intro a ha
  refine ⟨ha.1.1.1,lt_of_le_of_lt ?_ (show ((n+1:ℕ):ℝ) < |a.2| from ha.2)⟩
  have hh := Real.rpow_le_rpow (norm_nonneg _) (hR _ ha.1.2) hα
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (Nat.cast_nonneg j)).trans
    (hn.le.trans (by exact_mod_cast Nat.le_succ n))

theorem InClass.spatial (h : InClass ξ T p u) (hα : 0 ≤ α) :
    OtherClass P (WavePLC.spatial ξ α) T p u := by
  intro j R hR
  let D : Domain d := ⟨closedBall 0 R,⟨0,mem_closedBall_self hR.le⟩,isBounded_closedBall⟩
  obtain ⟨n,hn,hle⟩ := spatial_le_tau ξ hα D T j
  exact (h D n hn).mono hle fun _ ha => ⟨ha.1,subset_closure ha.2⟩

namespace SPA

/-- Remark 3.4 in dimension one. The other solution is given with the
stopped bound of Section 2 at a single permitted power. -/
theorem remark_3_4_one {Z : Noise 1 P} {u₀ v₀ : Space 1 → ℝ} {u v : RF 1 Ω}
    (hq : 0 < q) (hα : (1:ℝ) / q < α) (hf : tailMoment Z.ν q ≠ ∞)
    (hp : max q 2 ≤ p) (hl : LipschitzWith L σ)
    (hu : DaniellMild Z greenOne (free greenOne u₀ v₀) σ T u)
    (hc : InClass Z T 2 u)
    (hv : DaniellMild Z greenOne (free greenOne u₀ v₀) σ T v)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ R : ℝ, 0 < R →
      BoundedOn P (spatial Z α j) p (Icc 0 T ×ˢ closedBall 0 R) v) :
    Modification P T u v :=
  theorem_3_3_one ((le_max_right q 2).trans hp) hl hu hc hv
    (spatial_clocks Z hq (by simpa using hα) hf) hb

/-- Remark 3.4 in dimension two. The same small-jump exponent is used
for both solutions. -/
theorem remark_3_4_two {Z : Noise 2 P} {u₀ v₀ : Space 2 → ℝ} {u v : RF 2 Ω}
    (hq : q ∈ Ioc 0 p) (hα : (2:ℝ) / q < α) (hf : tailMoment Z.ν q ≠ ∞)
    (hs : SmallJumps Z p) (hp : p < 2) (hl : LipschitzWith L σ)
    (hu : DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u)
    (hc : InClass Z T p u)
    (hv : DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T v)
    (hb : ∀ j : ℕ, 1 ≤ j → ∀ R : ℝ, 0 < R →
      BoundedOn P (spatial Z α j) p (Icc 0 T ×ˢ closedBall 0 R) v) :
    Modification P T u v :=
  theorem_3_3_two hs hp hl hu hc hv (spatial_clocks Z hq.1 (by simpa using hα) hf) hb

end SPA
end WavePLC
