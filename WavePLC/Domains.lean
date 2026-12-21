module

public import WavePLC.Daniell

@[expose] public section

/-!
# What is meant by a bounded domain?

The construction works on arbitrary bounded nonempty observation sets.
For uniqueness it suffices to assume the bound on the closures of bounded
open connected sets, as in the usual meaning of "domain". One ball
containing the required enlarged footprint is enough for each comparison.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : WaveKernel d} {w : Point d → ℝ} {σ : ℝ → ℝ} {u v : RF d Ω} {L : ℝ≥0}

def OnDomains (ξ : Noise d P) (T p : ℝ) (u : RF d Ω) :=
  ∀ D : Domain d, IsOpen D.carrier → IsConnected D.carrier → ∀ n : ℕ, 1 ≤ n →
    BoundedOn P (tau ξ D T n) p (Icc 0 T ×ˢ closure D.carrier) u

theorem InClass.domains (hu : InClass ξ T p u) : OnDomains ξ T p u :=
  fun D _ _ => hu D

theorem unique_on_domains (he : Estimates ξ K T p) (hl : LipschitzWith L σ)
    (hu : IsMildSolution ξ K w σ T u) (hv : IsMildSolution ξ K w σ T v)
    (hbu : OnDomains ξ T p u) (hbv : OnDomains ξ T p v) : Modification P T u v := by
  intro a ht
  let D := Domain.singleton a.2
  obtain ⟨R,hR,hsub⟩ := (D.footprint_bounded T).subset_ball_lt 0 0
  let E : Domain d := ⟨ball 0 R,⟨0,mem_ball_self hR⟩,isBounded_ball⟩
  have hconn : IsConnected E.carrier := (convex_ball _ _).isConnected E.nonempty
  have hDE : D.carrier ⊆ E.carrier :=
    (D.subset_enlarged (ht.1.trans ht.2)).trans hsub
  have hQ : D.cone T ⊆ Icc 0 T ×ˢ closure E.carrier :=
    fun _ hy => ⟨hy.1,subset_closure (hsub (D.in_footprint hy))⟩
  refine cover_equality (tau_stopping ξ E T) (tau_cover ξ E T a.1) ?_
  intro n hn
  exact cone_uniqueness he hl hu hv hn (tau_stopping ξ E T n) (tau_domain ξ hDE T n)
    ((hbu E isOpen_ball hconn n hn).mono le_rfl hQ)
    ((hbv E isOpen_ball hconn n hn).mono le_rfl hQ) (mem_singleton_cone ht)

/-- For a solution the two readings of the domain condition agree. -/
theorem domains_iff (h : SmallJumps ξ p) (hb : K.SliceBound p T)
    (hw : FreeWave T w) (hl : LipschitzWith L σ) (hu : IsMildSolution ξ K w σ T u) :
    OnDomains ξ T p u ↔ InClass ξ T p u := by
  refine ⟨fun hdom => ?_,InClass.domains⟩
  obtain ⟨X,hX,hc,_⟩ := existence_uniqueness h hb hw hl
  have he := unique_on_domains (standard_estimates h hb) hl hX hu hc.inClass.domains hdom
  exact (he.inCones hc).inClass

end WavePLC
