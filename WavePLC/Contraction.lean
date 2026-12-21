module

public import WavePLC.Bounds

@[expose] public section

/-!
# The convolution estimate and contraction on a past cone

The analytic conditions below are proved separately for each wave kernel.
The comparison is local in space, with the same clock on both sides.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v H G X Y : RF d Ω}
  {L : ℝ≥0} {a : Point d} {c : ℝ} {B A : ℝ≥0∞}

structure Estimates (ξ : Noise d P) (K : WaveKernel d) (T p : ℝ) : Prop where
  pos : 0 < p
  slice : K.SliceBound p T
  moment : ∀ D : Domain d, ∀ n : ℕ, 1 ≤ n → MomentEstimate ξ p T D n

theorem standard_estimates (h : SmallJumps ξ p) (hb : K.SliceBound p T) :
    Estimates ξ K T p :=
  ⟨h.pos,hb,fun D _ hn => momentEstimate h D T hn⟩

theorem energy_time_bound {φ : ℝ → ℝ≥0∞} (hf : Measurable φ)
    (hp : 0 < p) (hτ : IsStoppingTime ξ.F τ)
    (hH : ξ.Predictable H)
    (hu : ∀ y, Earlier y a → stoppedCost P τ p H y ≤ B * φ y.1)
    (hK : (∫⁻ y, ‖K.val a y‖ₑ ^ p * φ y.1 ∂base d) ≤ A) :
    energy P τ p (integrand K H a) ≤ A * B := by
  rw [energy_eq hp (integrand_pred K hH a) (kernel_causal _ _ _) hτ]
  apply le_trans _ (mul_le_mul_left hK B)
  have hm : Measurable fun y => ‖K.val a y‖ₑ ^ p * φ y.1 :=
    ((K.meas a).eNorm.pow_const p).mul (hf.comp measurable_fst)
  rw [← lintegral_mul_const _ hm]
  apply lintegral_mono
  intro y
  change cost (P.restrict (before τ y.1)) p (fun ω => K.val a y * H (y,ω)) ≤
    ‖K.val a y‖ₑ ^ p * φ y.1 * B
  rw [cost_smul hp, mul_assoc, mul_comm (φ _)]
  by_cases hz : K.val a y = 0
  · simp [hz,ENNReal.zero_rpow_of_pos hp]
  exact mul_le_mul_right (hu y (K.causal a y hz)) _

theorem energy_bound_at (hp : 0 < p) (hτ : IsStoppingTime ξ.F τ)
    (hH : ξ.Predictable H)
    (hu : ∀ y, Earlier y a → stoppedCost P τ p H y ≤ B * weight c y.1)
    (hK : (∫⁻ y, ‖K.val a y‖ₑ ^ p * weight c y.1 ∂base d) ≤ A) :
    energy P τ p (integrand K H a) ≤ A * B :=
  energy_time_bound (φ := weight c) (by unfold weight; fun_prop) hp hτ hH hu hK

theorem energy_bound (hp : 0 < p) (hτ : IsStoppingTime ξ.F τ)
    (hH : ξ.Predictable H) (ha : a ∈ D.cone T) (hu : Weighted P τ p T D c B H)
    (hK : (∫⁻ y, ‖K.val a y‖ₑ ^ p * weight c y.1 ∂base d) ≤ A) :
    energy P τ p (integrand K H a) ≤ A * B :=
  energy_bound_at hp hτ hH (fun y hy => hu y (D.backward ha hy)) hK

theorem finite_energy (hp : 0 < p) (hb : K.SliceBound p T)
    (hH : ξ.Predictable H) (ha : a ∈ D.cone T)
    (hu : BoundedOn P τ p (D.cone T) H) (hτ : IsStoppingTime ξ.F τ) :
    energy P τ p (integrand K H a) ≠ ∞ := by
  obtain ⟨A,hA,hk⟩ := kernel_weight hp hb
  obtain ⟨B,hB,h⟩ := hu.weighted zero_le_one
  refine ne_top_of_le_ne_top ?_ (energy_bound hp hτ hH ha h (hk 1 zero_lt_one a ha.1))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA (by simp))
    (weight_fin _ _)) hB

theorem inputs_admissible (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hH : ξ.Predictable H) (hu : InCones ξ T p H) (a : Point d) (ht : a.1 ∈ Icc 0 T) :
    ξ.admissible (integrand K H a) := by
  have ha := mem_singleton_cone ht
  refine admissible_of_energy h ha (integrand_pred K hH a) (kernel_causal _ _ _) ?_
  exact fun n hn => finite_energy h.pos hb hH ha (hu _ n hn) (tau_stopping _ _ _ _)

theorem Estimates.step_bound (he : Estimates ξ K T p) (hw : FreeWave T w)
    (hH : ξ.Predictable H) (hX : IsStep ξ K w T H X)
    (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n)
    (hu : BoundedOn P τ p (D.cone T) H) :
    BoundedOn P τ p (D.cone T) X := by
  let _ := ξ.isProbability
  obtain ⟨C,hC,hb⟩ := he.moment D n hn
  obtain ⟨A,hA,hk⟩ := kernel_weight he.pos he.slice
  obtain ⟨B,hB,h⟩ := hu.weighted zero_le_one
  have hg : BoundedOn P τ p (D.cone T) (X - deterministic w) := by
    refine ⟨C * (A * (ENNReal.ofReal 1)⁻¹ * weight 1 T * B),
      ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA
        (by simp)) (weight_fin _ _)) hB),fun a ha => ?_⟩
    refine (hb ((kernel_causal _ _ _).localized ha) hτ hle (integrand_pred K hH a)
      (hX a ha.1)).trans (mul_le_mul_right ?_ _)
    refine (energy_bound he.pos hτ hH ha h (hk 1 zero_lt_one a ha.1)).trans ?_
    exact mul_le_mul_left (mul_le_mul_right (weight_mono zero_le_one ha.1.2) _) _
  simpa only [sub_add_cancel] using hg.add (hw.bounded P he.pos τ D) he.pos
    (ξ.deterministic_predictable hw.measurable).measurable

theorem Estimates.step_closed (he : Estimates ξ K T p) (hw : FreeWave T w)
    (hH : ξ.Predictable H) (hX : IsStep ξ K w T H X) (hu : InCones ξ T p H) :
    InCones ξ T p X :=
  fun D n hn => he.step_bound hw hH hX hn (tau_stopping ξ D T n) le_rfl (hu D n hn)

/-- Two inputs with a prescribed bound on their difference. -/
theorem Estimates.step_gain (he : Estimates ξ K T p) (L : ℝ≥0)
    (D : Domain d) (hn : 1 ≤ n) (w : Point d → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {τ : Clock Ω} {u v X Y : RF d Ω} {B : ℝ≥0∞},
      IsStoppingTime ξ.F τ → τ ≤ tau ξ D T n →
      ξ.Predictable u → ξ.Predictable v →
      IsStep ξ K w T u X → IsStep ξ K w T v Y →
      Weighted P τ p T D c ((L:ℝ≥0∞)^p * B) (u-v) →
      Weighted P τ p T D c (ratio p * B) (X-Y) := by
  obtain ⟨C,hC,hb⟩ := he.moment D n hn
  obtain ⟨A,hA,hk⟩ := kernel_weight he.pos he.slice
  obtain ⟨c,hc,hsmall⟩ := choose_rate he.pos (B := C * A * (L:ℝ≥0∞) ^ p)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hA)
      (ENNReal.rpow_ne_top_of_nonneg he.pos.le (by finiteness)))
  refine ⟨c,hc,?_⟩
  intro τ u v X Y B hτ hle hp hq hs ht hw a ha
  refine (hb ((kernel_causal _ _ _).localized ha) hτ hle (integrand_pred K (hp.sub hq) a)
    (hs.difference ht hp hq ha.1)).trans ?_
  refine (mul_le_mul_right (energy_bound he.pos hτ (hp.sub hq) ha
    hw (hk c hc a ha.1)) C).trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hsmall B) (weight c a.1))
  exact le_of_eq (by ring)

/-- Contraction of two steps sharing w, the coefficient and the same noise.
The rate c can depend on the domain and the cutoff. -/
theorem Estimates.contraction (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (D : Domain d) (hn : 1 ≤ n) (w : Point d → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {τ : Clock Ω} {u v X Y : RF d Ω} {B : ℝ≥0∞},
      IsStoppingTime ξ.F τ → τ ≤ tau ξ D T n →
      ξ.Predictable u → ξ.Predictable v →
      IsStep ξ K w T (σ ∘ u) X → IsStep ξ K w T (σ ∘ v) Y →
      Weighted P τ p T D c B (u-v) →
      Weighted P τ p T D c (ratio p * B) (X-Y) := by
  obtain ⟨c,hc,hg⟩ := he.step_gain L D hn w
  refine ⟨c,hc,?_⟩
  intro τ u v X Y B hτ hle hu hv hs ht hw
  exact hg hτ hle (hu.comp hl.continuous.measurable) (hv.comp hl.continuous.measurable)
    hs ht (hw.lipschitz he.pos hl)

end WavePLC
