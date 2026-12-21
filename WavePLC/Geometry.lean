module

public import LevyIntegration

@[expose] public section

/-!
# The past light cone

We use a bounded nonempty set of observation points. Openness and connectedness
play no role. The spatial slice at time s has radius T − s around this set.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

abbrev Point (d : ℕ) := LevyIntegration.ST d
abbrev RF (d : ℕ) (Ω : Type*) := LevyIntegration.Field d Ω

/-- Observation set D. -/
structure Domain (d : ℕ) where
  carrier : Set (Space d)
  nonempty : carrier.Nonempty
  bounded : Bornology.IsBounded carrier

variable {d : ℕ} {T : ℝ} {a y : Point d}

/-- Strict inequalities keep the boundary of the cone out of the kernel. -/
def Earlier (y a : Point d) : Prop :=
  0 < y.1 ∧ dist y.2 a.2 < a.1 - y.1

theorem Earlier.lt (h : Earlier y a) : y.1 < a.1 :=
  sub_pos.mp (dist_nonneg.trans_lt h.2)

theorem Earlier.trans {z : Point d} (h : Earlier z y) (g : Earlier y a) :
    Earlier z a := by
  refine ⟨h.1, ?_⟩
  exact (dist_triangle _ y.2 _).trans_lt
    ((add_lt_add h.2 g.2).trans_eq (by ring))

namespace Domain

def singleton (x : Space d) : Domain d := ⟨{x}, singleton_nonempty _, (finite_singleton _).isBounded⟩

/-- The closed spatial slice of the cone at time zero. -/
def footprint (D : Domain d) (T : ℝ) := {y | infDist y D.carrier ≤ T}

/-- Q_T(D), including the terminal time and the spatial boundary. -/
def cone (D : Domain d) (T : ℝ) : Set (Point d) :=
  {a | a.1 ∈ Icc 0 T ∧ infDist a.2 D.carrier ≤ T - a.1}

variable (D : Domain d)

theorem footprint_closed (T : ℝ) : IsClosed (D.footprint T) :=
  isClosed_le (continuous_infDist_pt D.carrier) continuous_const

theorem footprint_bounded (T : ℝ) : Bornology.IsBounded (D.footprint T) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp D.bounded
  refine isBounded_iff_forall_norm_le.mpr ⟨T + 1 + C, fun x hx => ?_⟩
  obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff (x := x) D.nonempty).mp
    (lt_add_of_le_of_pos (show infDist x D.carrier ≤ T from hx) zero_lt_one)
  rw [← dist_zero_right]
  exact (dist_triangle x y 0).trans (add_le_add hxy.le (by simpa using hC y hy))

theorem cone_closed (T : ℝ) : IsClosed (D.cone T) :=
  (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le ((continuous_infDist_pt D.carrier).comp continuous_snd)
      (continuous_const.sub continuous_fst))

theorem mem_cone (ht : a.1 ∈ Icc 0 T) (hx : a.2 ∈ closure D.carrier) :
    a ∈ D.cone T := by
  refine ⟨ht, ?_⟩
  rw [(mem_closure_iff_infDist_zero D.nonempty).mp hx]
  exact sub_nonneg.mpr ht.2

theorem in_footprint (ha : a ∈ D.cone T) : a.2 ∈ D.footprint T :=
  ha.2.trans (sub_le_self _ ha.1.1)

/-- The entire closed backward cone, including the boundary, stays in Q. -/
theorem backward_closed (ha : a ∈ D.cone T) (ht : 0 ≤ y.1)
    (hy : dist y.2 a.2 ≤ a.1 - y.1) : y ∈ D.cone T := by
  refine ⟨⟨ht,(sub_nonneg.mp (dist_nonneg.trans hy)).trans ha.1.2⟩, ?_⟩
  exact (infDist_le_infDist_add_dist (y := a.2)).trans
    ((add_le_add ha.2 hy).trans_eq (by ring))

/-- Every input point of the stochastic convolution stays in the same cone. -/
theorem backward (ha : a ∈ D.cone T) (hy : Earlier y a) : y ∈ D.cone T :=
  D.backward_closed ha hy.1.le hy.2.le

theorem footprint_mono {B : Domain d} (h : D.carrier ⊆ B.carrier) (T : ℝ) :
    D.footprint T ⊆ B.footprint T := by
  intro x hx
  exact le_trans ((le_infDist D.nonempty).mpr fun _ hy =>
    infDist_le_dist_of_mem (h hy)) hx

/-- Enlarge D once when a moment bound is only known on its closure. -/
def enlarged (T : ℝ) (hT : 0 ≤ T) : Domain d :=
  ⟨D.footprint T, D.nonempty.mono (fun x hx =>
    (infDist_le_dist_of_mem hx).trans (by simpa using hT)), D.footprint_bounded T⟩

theorem subset_enlarged (hT : 0 ≤ T) : D.carrier ⊆ (D.enlarged T hT).carrier := by
  intro x hx
  exact (infDist_le_dist_of_mem hx).trans (by simpa using hT)

end Domain

theorem mem_singleton_cone (ht : a.1 ∈ Icc 0 T) :
    a ∈ (Domain.singleton a.2).cone T :=
  Domain.mem_cone _ ht (subset_closure (mem_singleton _))

end WavePLC
