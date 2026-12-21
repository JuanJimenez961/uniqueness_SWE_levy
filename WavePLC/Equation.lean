module

public import WavePLC.Weight
public import WavePLC.Chong

@[expose] public section

/-!
# The mild equation and its solution classes

The deterministic term w includes both initial data. The two concrete
formulas are treated separately from stochastic integration. A field is
defined on all real times to match LevyIntegration. The equation and the
bounds are only imposed on the closed time interval [0,T].
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v H G : RF d Ω}
  {L : ℝ≥0} {a : Point d}

/-- Deterministic input needed by the mild equation. -/
structure FreeWave (T : ℝ) (w : Point d → ℝ) : Prop where
  measurable : Measurable w
  localBound : ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ a : Point d, a.1 ∈ Icc 0 T →
    ‖a.2‖ ≤ R → |w a| ≤ M

def integrand (K : WaveKernel d) (H : RF d Ω) (a : Point d) : RF d Ω :=
  fun z => K.val a z.1 * H z

omit [MeasurableSpace Ω] in
theorem kernel_causal (K : WaveKernel d) (H : RF d Ω) (a : Point d) :
    Causal a (integrand K H a) :=
  fun y ω h => K.causal a y (fun hz => h (by simp [integrand,hz]))

theorem integrand_pred (K : WaveKernel d) (h : ξ.Predictable H) (a : Point d) :
    ξ.Predictable (integrand K H a) :=
  predictable_product (ξ.deterministic_predictable (K.meas a)) h

omit [MeasurableSpace Ω] in
theorem integrand_volterra (K : WaveKernel d) (H : RF d Ω) :
    integrand K H = volterra (Function.uncurry K.val) H := by
  ext a z
  by_cases h : K.val a z.1 = 0
  · simp [integrand,volterra,h]
  have he := K.causal a z.1 h
  simp [integrand,volterra,strictPast,he.1,he.lt]

/-- X = w + stochastic convolution of H, at every deterministic point. -/
def IsStep (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ) (T : ℝ)
    (H X : RF d Ω) :=
  ∀ a : Point d, a.1 ∈ Icc 0 T →
    ξ.IsIntegral (integrand K H a) (fun ω => X (a,ω) - w a)

structure IsMildSolution (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (u : RF d Ω) : Prop where
  predictable : ξ.Predictable u
  equation : IsStep ξ K w T (σ ∘ u) u

/-- Almost sure equality at each fixed (t,x). -/
def Modification (P : Measure Ω) (T : ℝ) (u v : RF d Ω) :=
  ∀ a : Point d, a.1 ∈ Icc 0 T → atPoint u a =ᵐ[P] atPoint v a

def BoundedOn (P : Measure Ω) (τ : Clock Ω) (p : ℝ) (S : Set (Point d)) (u : RF d Ω) :=
  ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ a ∈ S, stoppedCost P τ p u a ≤ M

/-- Stopped moment class in Theorem 3.1, at the specified exponent. -/
def InClass (ξ : Noise d P) (T p : ℝ) (u : RF d Ω) :=
  ∀ D : Domain d, ∀ n : ℕ, 1 ≤ n →
    BoundedOn P (tau ξ D T n) p (Icc 0 T ×ˢ closure D.carrier) u

/-- A stronger bound on the entire backward region, used in the construction. -/
def InCones (ξ : Noise d P) (T p : ℝ) (u : RF d Ω) :=
  ∀ D : Domain d, ∀ n : ℕ, 1 ≤ n → BoundedOn P (tau ξ D T n) p (D.cone T) u

/-- Other clocks as in Theorem 3.3. Escape is stated on a single event of
probability one. The clocks are allowed to have ties. -/
structure OtherClocks (ξ : Noise d P) (η : ℕ → Clock Ω) : Prop where
  stopping : ∀ j, IsStoppingTime ξ.F (η j)
  mono : ∀ᵐ ω ∂P, Monotone (fun j => η j ω)
  escape : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ j in atTop, (t : WithTop ℝ≥0) ≤ η j ω

def OtherClass (P : Measure Ω) (η : ℕ → Clock Ω) (T p : ℝ) (u : RF d Ω) :=
  ∀ j : ℕ, ∀ R : ℝ, 0 < R →
    BoundedOn P (η j) p (Icc 0 T ×ˢ closedBall 0 R) u

theorem BoundedOn.mono {S V : Set (Point d)} {π : Clock Ω}
    (h : BoundedOn P τ p S u) (hτ : π ≤ τ) (hS : V ⊆ S) : BoundedOn P π p V u := by
  obtain ⟨M,hM,h⟩ := h
  exact ⟨M,hM,fun a ha => (cost_restrict_le P p _ (before_sub hτ _)).trans (h a (hS ha))⟩

theorem InCones.inClass (h : InCones ξ T p u) : InClass ξ T p u :=
  fun D n hn => (h D n hn).mono le_rfl (fun _ ha => D.mem_cone ha.1 ha.2)

theorem OtherClass.cone {η : ℕ → Clock Ω} (h : OtherClass P η T p u)
    (D : Domain d) (j : ℕ) : BoundedOn P (η j) p (D.cone T) u := by
  obtain ⟨R,hR,hb⟩ := (D.footprint_bounded T).exists_pos_norm_le
  exact (h j R hR).mono le_rfl fun a ha => ⟨ha.1,mem_closedBall_zero_iff.mpr
    (hb _ (D.in_footprint ha))⟩

theorem IsStep.difference {X Y : RF d Ω}
    (h : IsStep ξ K w T H X) (g : IsStep ξ K w T G Y)
    (hH : ξ.Predictable H) (hG : ξ.Predictable G) (ha : a.1 ∈ Icc 0 T) :
    ξ.IsIntegral (integrand K (H-G) a) (atPoint (X-Y) a) := by
  have hi := ξ.linear (integrand_pred K hH a) (integrand_pred K hG a) (h a ha) (g a ha)
  have he : integrand K (H-G) a = integrand K H a - integrand K G a := by
    ext z
    simp only [integrand,Pi.sub_apply,mul_sub]
  rw [he]
  exact integral_of_ae_eq hi (ae_of_all _ fun ω => by simp [atPoint])

/-- The integral with a vanishing kernel is zero, including t = 0. -/
theorem IsMildSolution.initial (h : IsMildSolution ξ K w σ T u) (hT : 0 ≤ T)
    (x : Space d) : ∀ᵐ ω ∂P, u ((0,x),ω) = w (0,x) := by
  have hz : integrand K (σ ∘ u) (0,x) = 0 := by
    ext z
    by_contra hn
    have he := kernel_causal K (σ ∘ u) (0,x) z.1 z.2 hn
    exact lt_irrefl 0 (he.1.trans he.lt)
  have hi := h.equation (0,x) ⟨le_rfl,hT⟩
  rw [hz] at hi
  let _ := ξ.isProbability
  filter_upwards [tendstoInMeasure_ae_unique hi.2 ξ.isIntegral_zero.2] with ω hω
  exact sub_eq_zero.mp hω

/-- Chong's theorem supplies a single predictable field for this step. -/
theorem step_exists (K : WaveKernel d) (hw : FreeWave T w) (hp : ξ.Predictable H)
    (ha : ∀ a : Point d, a.1 ∈ Icc 0 T → ξ.admissible (integrand K H a)) :
    ∃ X : RF d Ω, ξ.Predictable X ∧ IsStep ξ K w T H X := by
  obtain ⟨Y,hY,hI,_⟩ := chong_on_domain K.lower.measurable hp
  refine ⟨deterministic w + Y, (ξ.deterministic_predictable hw.measurable).add hY, ?_⟩
  intro a ht
  have h := ha a ht
  rw [integrand_volterra] at h ⊢
  exact integral_of_ae_eq (hI a h) (ae_of_all _ fun ω => by simp [deterministic,atPoint])

end WavePLC
