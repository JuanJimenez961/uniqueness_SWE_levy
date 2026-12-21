module

public import WavePLC.Contraction

@[expose] public section

/-!
# Iteration on a past light cone

The time simplex in PLC (2.8) gives the bound in (3.5) and (3.14).
The same calculation applies to Picard differences and to the stopped
difference of solutions, including solutions at different cutoff levels.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}


variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v H G X Y : RF d Ω}
  {L : ℝ≥0} {a : Point d} {A B : ℝ≥0∞} {j : ℕ}

/-- The volume of the ordered time simplex when t is nonnegative. -/
def simplex (j : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ j / j.factorial)

@[simp] theorem simplex_zero (t : ℝ) : simplex 0 t = 1 := by simp [simplex]

theorem simplex_meas (j : ℕ) : Measurable (simplex j) := by unfold simplex; fun_prop

theorem simplex_integral (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioo 0 t, simplex j s) = simplex (j+1) t := by
  have hf : IntegrableOn (fun s : ℝ => s ^ j / (j.factorial : ℝ)) (Ioo 0 t) := by
    exact (by fun_prop : Continuous (fun s : ℝ => s ^ j / (j.factorial : ℝ))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun s : ℝ => s ^ j / (j.factorial : ℝ)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := 0) (b := t))] with s hs
    exact div_nonneg (pow_nonneg hs.1.le j) (by positivity)
  unfold simplex
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht, intervalIntegral.integral_div, integral_pow,
    zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [div_div]

theorem simplex_decay (hA : A ≠ ∞) (hB : B ≠ ∞) (t : ℝ) :
    Tendsto (fun j : ℕ => B ^ j * A * simplex j t) atTop (𝓝 0) := by
  have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.summable_pow_div_factorial (B.toReal*t)).tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at hh
  have h := ENNReal.Tendsto.mul_const hh (Or.inr hA)
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with j
  simp only [Function.comp_apply, mul_pow, mul_div_assoc, ENNReal.ofReal_mul
    (pow_nonneg ENNReal.toReal_nonneg j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hB,simplex]
  ring

/-- H and G are the two inputs. The cost of their difference is bounded
by L^p times the previous cost. The two outputs may be replaced on the
stopped event, as in the comparison of different truncations. -/
structure DifferenceStep (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (D : Domain d) (T p : ℝ) (τ : Clock Ω) (L : ℝ≥0) (u v : RF d Ω) : Prop where
  data : ∃ H G X Y, ξ.Predictable H ∧ ξ.Predictable G ∧
    IsStep ξ K w T H X ∧ IsStep ξ K w T G Y ∧
    (∀ a ∈ D.cone T, stoppedCost P τ p (H-G) a ≤ (L:ℝ≥0∞)^p * stoppedCost P τ p u a) ∧
    (∀ a ∈ D.cone T, atPoint v a =ᵐ[P.restrict (before τ a.1)] atPoint (X-Y) a)

theorem IsStep.compare (hp : 0 < p) (hl : LipschitzWith L σ)
    (hu : ξ.Predictable u) (hv : ξ.Predictable v)
    (hX : IsStep ξ K w T (σ ∘ u) X) (hY : IsStep ξ K w T (σ ∘ v) Y)
    {U V : RF d Ω}
    (hx : ∀ a ∈ D.cone T, atPoint U a =ᵐ[P.restrict (before τ a.1)] atPoint X a)
    (hy : ∀ a ∈ D.cone T, atPoint V a =ᵐ[P.restrict (before τ a.1)] atPoint Y a) :
    DifferenceStep ξ K w D T p τ L (u-v) (U-V) :=
  ⟨_,_,_,_,hu.comp hl.continuous.measurable,hv.comp hl.continuous.measurable,hX,hY,
    fun a _ => lipschitz_cost hp hl _ (atPoint u a) (atPoint v a),
    fun a ha => (hx a ha).sub (hy a ha)⟩

/-- One integration changes t^j/j! into t^(j+1)/(j+1)!.
B depends on the cutoff, the kernel, the cone and L, but is independent of j. -/
theorem Estimates.simplex_step (he : Estimates ξ K T p) (D : Domain d) (hn : 1 ≤ n)
    (L : ℝ≥0) (w : Point d → ℝ) (hτ : IsStoppingTime ξ.F τ)
    (hle : τ ≤ tau ξ D T n) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ {j : ℕ} {A : ℝ≥0∞} {u v : RF d Ω},
      DifferenceStep ξ K w D T p τ L u v →
      (∀ y ∈ D.cone T, stoppedCost P τ p u y ≤ A * simplex j y.1) →
      ∀ a ∈ D.cone T, stoppedCost P τ p v a ≤ B * A * simplex (j+1) a.1 := by
  obtain ⟨C,hC,hb⟩ := he.moment D n hn
  obtain ⟨M,hM,hk⟩ := kernel_time_bound he.pos he.slice
  refine ⟨C*M*(L:ℝ≥0∞)^p, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hM)
    (ENNReal.rpow_ne_top_of_nonneg he.pos.le (by finiteness)),?_⟩
  intro j A u v hstep ih a ha
  obtain ⟨H,G,X,Y,hH,hG,hX,hY,hg,hxy⟩ := hstep.data
  have hi := hX.difference hY hH hG ha.1
  have hk' := hk (simplex j) (simplex_meas j) (fun _ => ENNReal.ofReal_ne_top) a ha.1
  rw [simplex_integral j ha.1.1] at hk'
  refine (cost_congr (hxy a ha)).le.trans ?_
  refine (hb ((kernel_causal _ _ _).localized ha) hτ hle
    (integrand_pred K (hH.sub hG) a) hi).trans ?_
  have hh (y : Point d) (hy : Earlier y a) :
      stoppedCost P τ p (H-G) y ≤ (L:ℝ≥0∞)^p * A * simplex j y.1 := by
    have hs := D.backward ha hy
    rw [mul_assoc]
    exact (hg y hs).trans (mul_le_mul_right (ih y hs) _)
  exact (mul_le_mul_right (energy_time_bound (simplex_meas j) he.pos hτ
    (hH.sub hG) hh hk') C).trans (le_of_eq (by ring))

/-- The common estimate behind PLC (3.5), (3.6) and (3.14). -/
theorem factorial_bound (he : Estimates ξ K T p) (hn : 1 ≤ n)
    (hτ : IsStoppingTime ξ.F τ) (hle : τ ≤ tau ξ D T n)
    {Z : ℕ → RF d Ω} (hs : ∀ i, DifferenceStep ξ K w D T p τ L (Z i) (Z (i+1)))
    (h₀ : BoundedOn P τ p (D.cone T) (Z 0)) :
    ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ j, ∀ a ∈ D.cone T,
      stoppedCost P τ p (Z j) a ≤ B ^ j * A * simplex j a.1 := by
  obtain ⟨A,hA,ha⟩ := h₀
  obtain ⟨B,hB,hb⟩ := he.simplex_step D hn L w hτ hle
  refine ⟨A,B,hA,hB,?_⟩
  intro j
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [pow_succ', mul_assoc B]
    exact hb (hs j) ih

/-- PLC (3.14) for a difference reproduced by one more integration. -/
theorem DifferenceStep.fixed_zero (h : DifferenceStep ξ K w D T p τ L u u)
    (he : Estimates ξ K T p) (hn : 1 ≤ n) (hτ : IsStoppingTime ξ.F τ)
    (hle : τ ≤ tau ξ D T n) (hb : BoundedOn P τ p (D.cone T) u) (ha : a ∈ D.cone T) :
    stoppedCost P τ p u a = 0 := by
  obtain ⟨A,B,hA,hB,hb⟩ := factorial_bound he hn hτ hle (Z := fun _ => u) (fun _ => h) hb
  exact bot_unique (ge_of_tendsto (simplex_decay hA hB a.1)
    (Eventually.of_forall fun j => hb j a ha))

end WavePLC
