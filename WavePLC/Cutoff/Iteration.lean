module

public import WavePLC.Cutoff.Representation

@[expose] public section

/-!
# Picard iteration at fixed cutoff, PLC (3.2) through (3.9)

On Q_T(D) the usual iterates for the trimmed noise are exactly the
iterates of the restricted equation. We bound successive differences and
the error by factorials. Uniformity concerns the ordinary p-moments
on the cone. The limit is identified almost surely at each fixed point.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}


variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {a : Point d} {X Z : ℕ → RF d Ω}

/-- The equation of each iterate, only at points of Q. -/
structure ConeIteration (ξ : Noise d P) (K : WaveKernel d) (w : Point d → ℝ)
    (σ : ℝ → ℝ) (T : ℝ) (D : Domain d) (n : ℕ) (X : ℕ → RF d Ω) : Prop where
  start : X 0 = deterministic w
  pred : ∀ j, ξ.Predictable (X j)
  step : ∀ j, ∀ a ∈ D.cone T,
    (trim ξ n).IsIntegral (integrand K (onCone D T (σ ∘ X j)) a)
      (fun ω => X (j+1) (a,ω) - w a)

theorem on_cone (hx : Picard (trim ξ n) K w σ T X) (D : Domain d) :
    ConeIteration ξ K w σ T D n X := by
  refine ⟨hx.start,fun j => (trim_predictable _ _ _).mp (hx.pred j),fun j a ha => ?_⟩
  rw [cone_integrand ha]
  exact hx.step j a ha.1

def FactorialOn (P : Measure Ω) (D : Domain d) (T p : ℝ) (Z : ℕ → RF d Ω) :=
  ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧ ∀ j, ∀ a ∈ D.cone T,
    cost P p (atPoint (Z j) a) ≤ B ^ j * A * simplex j a.1

theorem FactorialOn.uniform (h : FactorialOn P D T p Z) :
    Tendsto (fun j => ⨆ a ∈ D.cone T, cost P p (atPoint (Z j) a)) atTop (𝓝 0) := by
  obtain ⟨A,B,hA,hB,h⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (simplex_decay hA hB T)
    (fun _ => zero_le) (fun j => ?_)
  refine iSup_le fun a => iSup_le fun ha => (h j a ha).trans (mul_le_mul_right ?_ _)
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ha.1.1 ha.1.2 j) (by positivity))

private theorem ordinary_factorial (he : Estimates (trim ξ n) K T p) (hn : 1 ≤ n)
    (hs : ∀ j, DifferenceStep (trim ξ n) K w D T p (tau (trim ξ n) D T n) L (Z j) (Z (j+1)))
    (h₀ : BoundedOn P (tau (trim ξ n) D T n) p (D.cone T) (Z 0)) :
    FactorialOn P D T p Z := by
  obtain ⟨A,B,hA,hB,h⟩ := factorial_bound he hn (tau_stopping _ _ _ _) le_rfl hs h₀
  refine ⟨A,B,hA,hB,fun j a ha => ?_⟩
  have hh : before (tau (trim ξ n) D T n) a.1 = univ := by
    ext ω
    simp [before,tau_trim]
    exact le_top
  simpa only [stoppedCost,hh,Measure.restrict_univ] using h j a ha

theorem successive (hx : Picard (trim ξ n) K w σ T X) (he : Estimates (trim ξ n) K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (D : Domain d) (hn : 1 ≤ n) :
    FactorialOn P D T p (fun j => X (j+1) - X j) := by
  refine ordinary_factorial (w := w) (L := L) he hn (fun j => ?_)
    ((hx.inCones he hw hl 1 D n hn).sub (hx.inCones he hw hl 0 D n hn) he.pos
      (hx.pred 0).measurable)
  exact IsStep.compare he.pos hl (hx.pred (j+1)) (hx.pred j) (hx.step (j+1)) (hx.step j)
    (fun _ _ => EventuallyEq.refl _ _) (fun _ _ => EventuallyEq.refl _ _)

theorem error (hx : Picard (trim ξ n) K w σ T X) (he : Estimates (trim ξ n) K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hn : 1 ≤ n)
    (hu : Truncated ξ K w σ T p D n u) : FactorialOn P D T p (fun j => X j - u) := by
  have hp := hu.equation.predictable
  refine ordinary_factorial (w := w) (L := L) he hn (fun j => ?_)
    ((hx.inCones he hw hl 0 D n hn).sub (hu.moments.on_cone D _) he.pos hp.measurable)
  refine ⟨_,_,_,_,(hx.pred j).comp hl.continuous.measurable,
    onCone_pred D T (hp.comp hl.continuous.measurable),
    hx.step j,hu.equation.equation,?_,fun _ _ => EventuallyEq.refl _ _⟩
  intro a ha
  have hh : atPoint (σ ∘ X j - onCone D T (σ ∘ u)) a = atPoint (σ ∘ X j - σ ∘ u) a := by
    ext ω
    simp only [atPoint,Pi.sub_apply,onCone_eq ha]
  rw [stoppedCost,hh]
  exact lipschitz_cost he.pos hl _ (atPoint (X j) a) (atPoint u a)

/-- The two quantitative estimates and the pointwise almost sure limit.
The moment error is uniform in (t,x), with the supremum outside expectation. -/
structure ConvergesTo (P : Measure Ω) (D : Domain d) (T p : ℝ)
    (X : ℕ → RF d Ω) (u : RF d Ω) : Prop where
  increments : FactorialOn P D T p (fun j => X (j+1) - X j)
  error : FactorialOn P D T p (fun j => X j - u)
  uniform : Tendsto (fun j => ⨆ a ∈ D.cone T, cost P p (atPoint (X j - u) a)) atTop (𝓝 0)
  limit : ∀ a ∈ D.cone T, ∀ᵐ ω ∂P, Tendsto (fun j => X j (a,ω)) atTop (𝓝 (u (a,ω)))

theorem convergence (hx : Picard (trim ξ n) K w σ T X) (he : Estimates (trim ξ n) K T p)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hn : 1 ≤ n)
    (hu : Truncated ξ K w σ T p D n u) : ConvergesTo P D T p X u := by
  have hr := error hx he hw hl hn hu
  refine ⟨successive hx he hw hl D hn,hr,hr.uniform,fun a ha => ?_⟩
  have hc := hx.converges he hw hl ha.1
  have hm := hu.equation.predictable.measurable
  have hz : cost P p (atPoint (pointLimit X - u) a) = 0 := by
    refine bot_unique (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_)
    refine cost_fatou (u := fun j => atPoint (X j-u) a)
      (fun j => atPoint_meas ((hx.pred j).measurable.sub hm) a) ?_ ?_
    · filter_upwards [hc] with ω hω
      exact hω.sub tendsto_const_nhds
    · filter_upwards [ENNReal.tendsto_nhds_zero.mp hr.uniform ε hε] with j hj
      exact le_trans (le_iSup₂_of_le a ha le_rfl) hj
  have heq := (cost_zero_iff he.pos
    (atPoint_meas ((predictable_limit hx.pred).measurable.sub hm) a)).mp hz
  filter_upwards [hc, heq] with ω hω hzω
  have he' : pointLimit X (a,ω) = u (a,ω) := sub_eq_zero.mp hzω
  rwa [← he']

/-- In the plane we use the same power as in Theorem 3.1(b). -/
theorem iteration_two {Z : Noise 2 P} {w : Point 2 → ℝ} {D : Domain 2} {u : RF 2 Ω}
    (h : SmallJumps Z p) (hp : p < 2) (hw : FreeWave T w) (hl : LipschitzWith L σ)
    (hn : 1 ≤ n) (hu : Truncated Z waveTwo w σ T p D n u) :
    ∃ X, ConeIteration Z waveTwo w σ T D n X ∧ ConvergesTo P D T p X u := by
  have hs := small_unchanged h hn
  have hb := waveTwo_bound hs.pos hp T
  obtain ⟨X,hx⟩ := picard_exists hs hb hw hl
  exact ⟨X,on_cone hx D,convergence hx (standard_estimates hs hb) hw hl hn hu⟩

/-- On the line one sequence of Picard iterates works for every p ≥ 2. -/
theorem iteration_one {Z : Noise 1 P} {w : Point 1 → ℝ} {D : Domain 1} {u : RF 1 Ω}
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hn : 1 ≤ n)
    (hu : ∀ p, 2 ≤ p → Truncated Z waveOne w σ T p D n u) :
    ∃ X, ConeIteration Z waveOne w σ T D n X ∧ ∀ p, 2 ≤ p → ConvergesTo P D T p X u := by
  have hs := smallJumps_two (trim Z n)
  obtain ⟨X,hx⟩ := picard_exists hs (waveOne_bound hs.pos T) hw hl
  exact ⟨X,on_cone hx D,fun p hp => convergence hx (High.estimates_real _ T hp)
    hw hl hn (hu p hp)⟩

/-- Step 1 in dimension one, including convergence, local bounds and uniqueness. -/
theorem fixed_cutoff_one (Z : Noise 1 P) {f : Point 1 → ℝ} (hw : FreeWave T f)
    (hl : LipschitzWith L σ) (D : Domain 1) (hn : 1 ≤ n) :
    ∃ u X, ConeIteration Z waveOne f σ T D n X ∧
      (∀ p, 2 ≤ p → Truncated Z waveOne f σ T p D n u ∧ ConvergesTo P D T p X u) ∧
      ∀ v, Truncated Z waveOne f σ T 2 D n v → Modification P T u v := by
  obtain ⟨Y,hY⟩ := family_one Z hw hl
  have hu (p) (hp : 2 ≤ p) : Truncated Z waveOne f σ T p D n (Y D (n-1)) := by
    simpa only [Nat.sub_add_cancel hn] using hY p hp D (n-1)
  obtain ⟨X,hX,hx⟩ := iteration_one hw hl hn hu
  refine ⟨_,X,hX,fun p hp => ⟨hu p hp,hx p hp⟩,fun v hv => ?_⟩
  have h := hu 2 le_rfl
  exact restricted_unique (estimates_two_one _ _) hl h.equation hv.equation
    ((local_iff_restricted Z D hn).mp h.moments) ((local_iff_restricted Z D hn).mp hv.moments)

/-- Step 1 in dimension two, with the given small-jump and drift hypotheses. -/
theorem fixed_cutoff_two {Z : Noise 2 P} {f : Point 2 → ℝ} (h : SmallJumps Z p)
    (hp : p < 2) (hw : FreeWave T f) (hl : LipschitzWith L σ) (D : Domain 2) (hn : 1 ≤ n) :
    ∃ u X, ConeIteration Z waveTwo f σ T D n X ∧
      Truncated Z waveTwo f σ T p D n u ∧ ConvergesTo P D T p X u ∧
      ∀ v, Truncated Z waveTwo f σ T p D n v → Modification P T u v := by
  obtain ⟨u,hu,hi⟩ := truncated_exists h (waveTwo_bound h.pos hp T) hw hl D hn
  obtain ⟨X,hX,hx⟩ := iteration_two h hp hw hl hn hu
  exact ⟨u,X,hX,hu,hx,hi⟩

end WavePLC.Cutoff
