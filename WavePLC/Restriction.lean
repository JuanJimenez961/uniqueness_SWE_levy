module

public import WavePLC.Existence

@[expose] public section

/-!
# Restricting the noise to a past cone

The equation restricted to Q_T(D) is posed at every output x. Even outside
the cone, the moment bound uses the clock for D. The version constructed
below can be chosen equal to the full solution on Q_T(D).
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v H : RF d Ω}
  {L : ℝ≥0} {a : Point d}

def onCone (D : Domain d) (T : ℝ) (H : RF d Ω) : RF d Ω :=
  (Prod.fst ⁻¹' D.cone T).indicator H

theorem onCone_pred (D : Domain d) (T : ℝ) (h : ξ.Predictable H) :
    ξ.Predictable (onCone D T H) :=
  (ξ.predictableRegion_of_measurable (D.cone_closed T).measurableSet).indicator h

omit [MeasurableSpace Ω] in
theorem onCone_eq (ha : a ∈ D.cone T) (H : RF d Ω) (ω : Ω) : onCone D T H (a,ω) = H (a,ω) :=
  indicator_of_mem (show (a,ω) ∈ Prod.fst ⁻¹' D.cone T from ha) H

omit [MeasurableSpace Ω] in
theorem onCone_zero (ha : a ∉ D.cone T) (H : RF d Ω) (ω : Ω) : onCone D T H (a,ω) = 0 :=
  indicator_of_notMem (show (a,ω) ∉ Prod.fst ⁻¹' D.cone T from ha) H

omit [MeasurableSpace Ω] in
theorem cone_integrand (ha : a ∈ D.cone T) (K : WaveKernel d) (H : RF d Ω) :
    integrand K (onCone D T H) a = integrand K H a := by
  ext ⟨y,ω⟩
  by_cases h : K.val a y = 0
  · simp [integrand,h]
  exact congrArg (K.val a y * ·) (onCone_eq (D.backward ha (K.causal _ _ h)) H ω)

omit [MeasurableSpace Ω] in
theorem onCone_localized (D : Domain d) (ha : a.1 ∈ Icc 0 T) (K : WaveKernel d) (H : RF d Ω) :
    Localized D T a (integrand K (onCone D T H) a) := by
  refine ⟨ha,kernel_causal _ _ _,fun ω y hy => ?_⟩
  by_cases h : K.val a y = 0
  · simp [integrand,h]
  have he := K.causal _ _ h
  have hn : y ∉ D.cone T :=
    fun hm => hy ⟨⟨he.1,hm.1.2⟩,D.in_footprint hm⟩
  simp [integrand,onCone_zero hn]

structure IsRestricted (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (D : Domain d) (v : RF d Ω) : Prop where
  predictable : ξ.Predictable v
  equation : IsStep ξ K w T (onCone D T (σ ∘ v)) v

def RestrictedClass (ξ : Noise d P) (T p : ℝ) (D : Domain d) (v : RF d Ω) :=
  ∀ n : ℕ, 1 ≤ n → ∀ R : ℝ, 0 < R →
    BoundedOn P (tau ξ D T n) p (Icc 0 T ×ˢ closedBall 0 R) v

theorem RestrictedClass.cone (h : RestrictedClass ξ T p D v) (E : Domain d) (hn : 1 ≤ n) :
    BoundedOn P (tau ξ D T n) p (E.cone T) v := by
  obtain ⟨R,hR,hb⟩ := (E.footprint_bounded T).exists_pos_norm_le
  exact (h n hn R hR).mono le_rfl fun a ha => ⟨ha.1,mem_closedBall_zero_iff.mpr
    (hb _ (E.in_footprint ha))⟩

/-- A bound on Q_T(D) gives a bound on every bounded output set. -/
theorem restricted_bound (he : Estimates ξ K T p) (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hv : IsRestricted ξ K w σ T D v)
    (hbv : ∀ n : ℕ, 1 ≤ n → BoundedOn P (tau ξ D T n) p (D.cone T) v) :
    RestrictedClass ξ T p D v := by
  let _ := ξ.isProbability
  intro n hn R hR
  let τ := tau ξ D T n
  let H := onCone D T (σ ∘ v)
  have hH : ξ.Predictable H := onCone_pred D T (hv.predictable.comp hl.continuous.measurable)
  obtain ⟨B,hB,h⟩ := ((hbv n hn).lipschitz he.pos hl).weighted zero_le_one
  have hfull (y : Point d) : stoppedCost P τ p H y ≤ B * weight 1 y.1 := by
    by_cases hy : y ∈ D.cone T
    · have heq : atPoint H y = atPoint (σ ∘ v) y := funext (onCone_eq hy _)
      rw [stoppedCost,heq]
      exact h y hy
    · simp [stoppedCost,cost,atPoint,H,onCone_zero hy,ENNReal.zero_rpow_of_pos he.pos]
  let S : Set (Point d) := Icc 0 T ×ˢ closedBall 0 R
  obtain ⟨C,hC,hb⟩ := he.moment D n hn
  obtain ⟨A,hA,hk⟩ := kernel_weight he.pos he.slice
  have hg : BoundedOn P τ p S (v - deterministic w) := by
    refine ⟨C * (A * (ENNReal.ofReal 1)⁻¹ * weight 1 T * B),
      ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA
        (by simp)) (weight_fin _ _)) hB),fun a ha => ?_⟩
    refine (hb (onCone_localized D ha.1 K _) (tau_stopping ξ D T n) le_rfl
      (integrand_pred K hH a) (hv.equation a ha.1)).trans (mul_le_mul_right ?_ _)
    refine (energy_bound_at he.pos (tau_stopping ξ D T n) hH (fun y _ => hfull y)
      (hk 1 zero_lt_one a ha.1)).trans ?_
    exact mul_le_mul_left (mul_le_mul_right (weight_mono zero_le_one ha.1.2) _) _
  have hf : BoundedOn P τ p S (deterministic w) := by
    let E : Domain d := ⟨closedBall 0 R,⟨0,mem_closedBall_self hR.le⟩,isBounded_closedBall⟩
    exact (hw.bounded P he.pos τ E).mono le_rfl
      fun _ ha => E.mem_cone ha.1 (subset_closure ha.2)
  simpa only [sub_add_cancel] using hg.add hf he.pos
    (ξ.deterministic_predictable hw.measurable).measurable

/-- A common deterministic spatial restriction can only decrease the
difference of two inputs. The observation cone E need not equal D. -/
theorem IsStep.compare_restricted {E : Domain d} {X Y : RF d Ω}
    (hp : 0 < p) (hl : LipschitzWith L σ) (hu : ξ.Predictable u) (hv : ξ.Predictable v)
    (hX : IsStep ξ K w T (onCone D T (σ ∘ u)) X)
    (hY : IsStep ξ K w T (onCone D T (σ ∘ v)) Y) :
    DifferenceStep ξ K w E T p τ L (u-v) (X-Y) := by
  have h1 := onCone_pred D T (hu.comp hl.continuous.measurable)
  have h2 := onCone_pred D T (hv.comp hl.continuous.measurable)
  refine ⟨_,_,_,_,h1,h2,hX,hY,?_,fun _ _ => EventuallyEq.refl _ _⟩
  intro y _
  unfold onCone
  rw [← indicator_sub']
  refine le_trans (cost_mono hp ?_) (lipschitz_cost hp hl _ (atPoint u y) (atPoint v y))
  intro ω
  rw [eNorm_le_iff_norm_le,Real.norm_eq_abs,Real.norm_eq_abs]
  exact Noise.abs_indicator_le _ _ (y,ω)

theorem restricted_unique (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsRestricted ξ K w σ T D u) (hv : IsRestricted ξ K w σ T D v)
    (hbu : RestrictedClass ξ T p D u) (hbv : RestrictedClass ξ T p D v) :
    Modification P T u v := by
  intro a ht
  let E := Domain.singleton a.2
  have ha : a ∈ E.cone T := mem_singleton_cone ht
  let π := fun n ω => min (tau ξ E T n ω) (tau ξ D T n ω)
  have hs (n : ℕ) : IsStoppingTime ξ.F (π n) :=
    (tau_stopping ξ E T n).min (tau_stopping ξ D T n)
  refine cover_equality hs ?_ ?_
  · filter_upwards [tau_escape ξ E T,tau_escape ξ D T] with ω h1 h2
    obtain ⟨n,hn,hπ,hη⟩ := ((eventually_ge_atTop 1).and (h1.and h2)).exists
    exact ⟨n,hn,le_min (le_top.trans hπ.ge) (le_top.trans hη.ge)⟩
  intro n hn
  have h1 : π n ≤ tau ξ E T n := fun _ => min_le_left _ _
  have h2 : π n ≤ tau ξ D T n := fun _ => min_le_right _ _
  have hb := ((hbu.cone E hn).sub (hbv.cone E hn) he.pos
    hv.predictable.measurable).mono h2 Subset.rfl
  have hstep : DifferenceStep ξ K w E T p (π n) L (u-v) (u-v) :=
    IsStep.compare_restricted he.pos hl hu.predictable hv.predictable hu.equation hv.equation
  exact zero_stopped_difference he.pos hu.predictable.measurable hv.predictable.measurable
    (hstep.fixed_zero he hn (hs n) h1 hb ha)

/-- Keep exactly the original representative on Q and extend it by one
predictable convolution outside Q. -/
theorem restriction_exists (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hc : InCones ξ T p u) (D : Domain d) :
    ∃ v, IsRestricted ξ K w σ T D v ∧
      (∀ a ∈ D.cone T, ∀ ω, v (a,ω) = u (a,ω)) := by
  have hp := onCone_pred D T (hu.predictable.comp hl.continuous.measurable)
  obtain ⟨X,hX,_,hi⟩ := convolution_exists h hb hw hp
    ((hc.lipschitz h.pos hl).restrict h.pos _)
  let v := X + onCone D T (u-X)
  have he (a : Point d) (ha : a ∈ D.cone T) (ω : Ω) : v (a,ω) = u (a,ω) := by
    rw [show v (a,ω) = X (a,ω) + onCone D T (u-X) (a,ω) from rfl,onCone_eq ha]
    simp
  have he' : onCone D T (σ ∘ v) = onCone D T (σ ∘ u) := by
    ext ⟨y,ω⟩
    by_cases hy : y ∈ D.cone T
    · rw [onCone_eq hy,onCone_eq hy, Function.comp_apply,he y hy]; rfl
    · rw [onCone_zero hy,onCone_zero hy]
  refine ⟨v,⟨hX.add (onCone_pred D T (hu.predictable.sub hX)),?_⟩,he⟩
  rw [he']
  intro a ht
  by_cases ha : a ∈ D.cone T
  · rw [cone_integrand ha]
    simp_rw [he a ha]
    exact hu.equation a ht
  · have hx (ω : Ω) : v (a,ω) = X (a,ω) := by simp [v,onCone_zero ha]
    simp_rw [hx]
    exact hi a ht

theorem restricted_class_of_eq (he : Estimates ξ K T p) (hw : FreeWave T w)
    (hl : LipschitzWith L σ) (hc : InCones ξ T p u)
    (hv : IsRestricted ξ K w σ T D v) (heq : ∀ a ∈ D.cone T, ∀ ω, v (a,ω) = u (a,ω)) :
    RestrictedClass ξ T p D v := by
  apply restricted_bound he hw hl hv
  intro n hn
  obtain ⟨M,hM,hu⟩ := hc D n hn
  refine ⟨M,hM,fun a ha => ?_⟩
  rw [stoppedCost,show atPoint v a = atPoint u a from funext (heq a ha)]
  exact hu a ha

/-- Remark 3.2, with uniqueness of the restricted solution in its stopped class. -/
theorem past_light_cone (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hc : InCones ξ T p u) (D : Domain d) :
    ∃ v, IsRestricted ξ K w σ T D v ∧ RestrictedClass ξ T p D v ∧
      (∀ a ∈ D.cone T, atPoint u a =ᵐ[P] atPoint v a) ∧
      ∀ z, IsRestricted ξ K w σ T D z → RestrictedClass ξ T p D z → Modification P T v z := by
  obtain ⟨v,hv,heq⟩ := restriction_exists h hb hw hl hu hc D
  have he := standard_estimates h hb
  have hvb := restricted_class_of_eq he hw hl hc hv heq
  exact ⟨v,hv,hvb,fun a ha => ae_of_all _ fun ω => (heq a ha ω).symm, fun _ hz =>
    restricted_unique he hl hv hz hvb⟩

end WavePLC
