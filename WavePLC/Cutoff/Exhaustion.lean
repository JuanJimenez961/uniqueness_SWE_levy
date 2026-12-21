module

public import WavePLC.Cutoff.Local

@[expose] public section

/-!
# From bounded observation sets to all of space

First compare two restricted solutions on the smaller backward region.
Then take a countable exhaustion by closed balls. For each deterministic
point the sequence stabilizes almost surely. This suffices to define one
predictable field and to verify its equation.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}
variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω}
  {L : ℝ≥0} {m : ℕ}
variable {E : Domain d} {Y : Domain d → RF d Ω}

theorem cone_subset (hDE : D.carrier ⊆ E.carrier) (T : ℝ) : D.cone T ⊆ E.cone T :=
  fun z hz => ⟨hz.1,D.footprint_mono hDE (T-z.1) hz.2⟩

/-- Step 2. The same estimate works at every point of the smaller cone.
It uses the earlier clock, which belongs to the larger observation set. -/
theorem nested (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsRestricted ξ K w σ T D u) (hv : IsRestricted ξ K w σ T E v)
    (hbu : RestrictedClass ξ T p D u) (hbv : RestrictedClass ξ T p E v)
    (hDE : D.carrier ⊆ E.carrier) (ha : a ∈ D.cone T) :
    atPoint u a =ᵐ[P] atPoint v a := by
  refine cover_equality (tau_stopping ξ E T) (tau_cover ξ E T a.1) ?_
  intro n hn
  have hτ := tau_stopping ξ E T n
  have hle := tau_domain ξ hDE T n
  have hb := ((hbu.cone D hn).mono hle Subset.rfl).sub
    (hbv.cone D hn) he.pos hv.predictable.measurable
  have hstep : DifferenceStep ξ K w D T p (tau ξ E T n) L (u-v) (u-v) := by
    have hp := onCone_pred D T (hu.predictable.comp hl.continuous.measurable)
    have hq := onCone_pred E T (hv.predictable.comp hl.continuous.measurable)
    refine ⟨_,_,_,_,hp,hq,hu.equation,hv.equation,?_,fun _ _ => EventuallyEq.refl _ _⟩
    intro y hy
    have heq : atPoint (onCone D T (σ ∘ u) - onCone E T (σ ∘ v)) y =
        atPoint (σ ∘ u - σ ∘ v) y := by
      ext ω
      simp only [atPoint,Pi.sub_apply,onCone_eq hy,onCone_eq (cone_subset hDE T hy)]
    rw [stoppedCost,heq]
    exact lipschitz_cost he.pos hl _ (atPoint u y) (atPoint v y)
  exact zero_stopped_difference he.pos hu.predictable.measurable hv.predictable.measurable
    (hstep.fixed_zero he hn hτ hle hb ha)

def balls (d i : ℕ) : Domain d :=
  ⟨closedBall 0 i,⟨0,mem_closedBall_self (by positivity)⟩,isBounded_closedBall⟩

theorem eventually_contains (D : Domain d) :
    ∀ᶠ i in atTop, D.carrier ⊆ (balls d i).carrier := by
  obtain ⟨R,_,hR⟩ := D.bounded.exists_pos_norm_le
  obtain ⟨k,hk⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop k] with i hi
  exact fun x hx => mem_closedBall_zero_iff.mpr ((hR x hx).trans
    (hk.le.trans (by exact_mod_cast hi)))

def assemble (Y : Domain d → RF d Ω) : RF d Ω :=
  pointLimit fun i => Y (balls d i)

theorem assemble_pred (hY : ∀ D, ξ.Predictable (Y D)) : ξ.Predictable (assemble Y) :=
  predictable_limit fun _ => hY _

theorem assemble_agrees (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hY : ∀ D, IsRestricted ξ K w σ T D (Y D) ∧ RestrictedClass ξ T p D (Y D))
    (ha : a ∈ D.cone T) :
    atPoint (assemble Y) a =ᵐ[P] atPoint (Y D) a := by
  have H (j : ℕ) : ∀ᵐ ω ∂P, D.carrier ⊆ (balls d j).carrier →
      Y D (a,ω) = Y (balls d j) (a,ω) := by
    by_cases hj : D.carrier ⊆ (balls d j).carrier
    · filter_upwards [nested he hl (hY D).1 (hY (balls d j)).1
        (hY D).2 (hY (balls d j)).2 hj ha] with ω hω _ using hω
    · exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [ae_all_iff.mpr H] with ω hω
  apply Tendsto.liminf_eq
  exact tendsto_const_nhds.congr' ((eventually_contains D).mono fun j hj => hω j hj)

theorem assemble_class (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hY : ∀ D, IsRestricted ξ K w σ T D (Y D) ∧ RestrictedClass ξ T p D (Y D)) :
    InCones ξ T p (assemble Y) := by
  intro D n hn
  obtain ⟨M,hM,h⟩ := (hY D).2.cone D hn
  refine ⟨M,hM,fun a ha => ?_⟩
  exact (cost_congr (ae_restrict_of_ae (assemble_agrees he hl hY ha))).le.trans (h a ha)

/-- Step 3. The equation holds at every fixed output of the assembled
field. There is no need to choose an event of equality over a continuum. -/
theorem assemble_solves (h : SmallJumps ξ p) (hb : K.SliceBound p T) (hl : LipschitzWith L σ)
    (hY : ∀ D, IsRestricted ξ K w σ T D (Y D) ∧ RestrictedClass ξ T p D (Y D)) :
    IsMildSolution ξ K w σ T (assemble Y) := by
  let _ := ξ.isProbability
  have he := standard_estimates h hb
  have hu := assemble_pred fun D => (hY D).1.predictable
  have hc := assemble_class he hl hY
  have hp := hu.comp hl.continuous.measurable
  refine ⟨hu,fun a ht => ?_⟩
  let D := Domain.singleton a.2
  have ha : a ∈ D.cone T := mem_singleton_cone ht
  have hI := integrand_pred K hp a
  obtain ⟨I,hi⟩ := Noise.integral_exists hI
    (inputs_admissible h hb hp (hc.lipschitz h.pos hl) a ht)
  have hj := (hY D).1.equation a ht
  rw [cone_integrand ha] at hj
  have hJ := integrand_pred K ((hY D).1.predictable.comp hl.continuous.measurable) a
  have hh : I =ᵐ[P] (fun ω => Y D (a,ω) - w a) := by
    apply hi.congr_ae hj hI hJ
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hI.measurable hJ.measurable)).mpr
    apply ae_of_all
    intro y
    by_cases hz : K.val a y = 0
    · exact ae_of_all _ fun _ => by simp [integrand,hz]
    filter_upwards [assemble_agrees he hl hY (D.backward ha (K.causal _ _ hz))] with ω hω
    exact congrArg (fun r => K.val a y * σ r) hω
  apply integral_of_ae_eq hi
  filter_upwards [hh,assemble_agrees he hl hY ha] with ω hω hω'
  exact hω.trans (congrArg (· - w a) hω'.symm)

end WavePLC.Cutoff
