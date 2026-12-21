module

public import WavePLC.Radial
public import WavePLC.Estimate

@[expose] public section

/-!
# Wave kernels and their support

Only the positive-time part of the kernel is integrated. Its value on the
spatial boundary is zero. Lower semicontinuity gives the joint Borel
measurability used in the predictable version theorem.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

open Real

structure WaveKernel (d : ℕ) where
  val : Point d → Point d → ℝ
  nonneg : ∀ a y, 0 ≤ val a y
  causal : ∀ a y, val a y ≠ 0 → Earlier y a
  lower : LowerSemicontinuous (Function.uncurry val)

instance {d : ℕ} (y a : Point d) : Decidable (Earlier y a) := by unfold Earlier; infer_instance

variable {d : ℕ} {p T : ℝ}

theorem WaveKernel.meas (K : WaveKernel d) (a : Point d) : Measurable (K.val a) :=
  K.lower.measurable.comp measurable_prodMk_left

def WaveKernel.SliceBound (K : WaveKernel d) (p T : ℝ) :=
  ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ a : Point d, a.1 ∈ Icc 0 T → ∀ s : ℝ, s ∈ Ioo 0 a.1 →
    cost volume p (fun y => K.val a (s,y)) ≤ A

theorem earlier_open (d : ℕ) : IsOpen {z : Point d × Point d | Earlier z.2 z.1} :=
  (isOpen_lt (continuous_const (y := (0:ℝ)))
    (show Continuous (fun z : Point d × Point d => z.2.1) from continuous_snd.fst)).inter
    (isOpen_lt (continuous_snd.snd.dist continuous_fst.snd)
      (continuous_fst.fst.sub continuous_snd.fst))

def greenOne (r : ℝ) (x : Space 1) := if ‖x‖ < r then (1:ℝ) / 2 else 0

def waveOne : WaveKernel 1 where
  val a y := if Earlier y a then 1 / 2 else 0
  nonneg := by intros; split <;> norm_num
  causal := by intro a y h; by_contra he; exact h (ite_eq_right he)
  lower := by
    apply lowerSemicontinuous_iff_isOpen_preimage.mpr
    intro c
    change IsOpen {z : Point 1 × Point 1 | c < if Earlier z.2 z.1 then 1/2 else 0}
    have he : {z : Point 1 × Point 1 | c < if Earlier z.2 z.1 then 1/2 else 0} =
        {z | c < (0:ℝ)} ∪ ({z | Earlier z.2 z.1} ∩ {z | c < (1:ℝ)/2}) := by
      ext z
      simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
      split <;> grind
    rw [he]
    exact (isOpen_lt continuous_const continuous_const).union ((earlier_open _).inter
      (isOpen_lt continuous_const continuous_const))

def waveTwoDenominator (a y : Point 2) := 2 * π * √((a.1-y.1)^2 - dist y.2 a.2 ^ 2)

private theorem waveTwoDenominator_pos {a y : Point 2} (h : Earlier y a) : 0 < waveTwoDenominator a y := by
  have : 0 < (a.1-y.1)^2 - dist y.2 a.2 ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ h.2 dist_nonneg (by decide))
  unfold waveTwoDenominator
  positivity

def waveTwo : WaveKernel 2 where
  val a y := if Earlier y a then (waveTwoDenominator a y)⁻¹ else 0
  nonneg := by
    intro a y
    split
    · rename_i he
      exact (inv_pos.mpr (waveTwoDenominator_pos he)).le
    · exact le_rfl
  causal := by intro a y h; by_contra he; exact h (ite_eq_right he)
  lower := by
    apply lowerSemicontinuous_iff_isOpen_preimage.mpr
    intro c
    change IsOpen {z : Point 2 × Point 2 |
      c < if Earlier z.2 z.1 then (waveTwoDenominator z.1 z.2)⁻¹ else 0}
    have he : {z : Point 2 × Point 2 |
        c < if Earlier z.2 z.1 then (waveTwoDenominator z.1 z.2)⁻¹ else 0} =
        {z | c < (0:ℝ)} ∪ ({z | Earlier z.2 z.1} ∩ {z | c * waveTwoDenominator z.1 z.2 < 1}) := by
      ext z
      simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
      split
      · rename_i h
        have ha := waveTwoDenominator_pos h
        rw [← one_div, lt_div_iff₀ ha]
        exact ⟨fun hx => Or.inr ⟨h,hx⟩,fun hx =>
          hx.elim (fun hn => (mul_neg_of_neg_of_pos hn ha).trans zero_lt_one) And.right⟩
      · rename_i h
        simp [h]
    rw [he]
    exact (isOpen_lt continuous_const continuous_const).union ((earlier_open _).inter
      (isOpen_lt (by unfold waveTwoDenominator; fun_prop) continuous_const))

theorem waveOne_slice (a : Point 1) {s : ℝ} (hs : 0 < s) (y : Space 1) :
    waveOne.val a (s,y) = greenOne (a.1 - s) (y - a.2) := by
  simp [waveOne,Earlier,hs,greenOne,dist_eq_norm]

theorem waveTwo_slice (a : Point 2) {s : ℝ} (hs : 0 < s) (y : Space 2) :
    waveTwo.val a (s,y) = greenTwo (a.1 - s) (y - a.2) := by
  simp [waveTwo,Earlier,hs,greenTwo,waveTwoDenominator,dist_eq_norm]

theorem greenOne_mass (hp : 0 < p) (r : ℝ) :
    cost volume p (greenOne r) = ‖(1:ℝ) / 2‖ₑ ^ p * volume (ball (0:Space 1) r) := by
  have he : greenOne r = (ball (0:Space 1) r).indicator (fun _ => 1/2 : Space 1 → ℝ) := by
    ext x
    simp [greenOne, indicator]
  rw [he,cost_indicator hp measurableSet_ball,cost_const,Measure.restrict_apply_univ]

theorem waveOne_bound (hp : 0 < p) (T : ℝ) : waveOne.SliceBound p T := by
  refine ⟨‖(1:ℝ) / 2‖ₑ ^ p * volume (ball (0:Space 1) T), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) measure_ball_lt_top.ne, ?_⟩
  intro a ha s hs
  simp_rw [waveOne_slice a hs.1]
  unfold cost
  rw [lintegral_sub_right_eq_self (fun y => ‖greenOne (a.1 - s) y‖ₑ ^ p)]
  exact (greenOne_mass hp _).le.trans
    (mul_le_mul_right (measure_mono (ball_subset_ball ((sub_le_self _ hs.1.le).trans ha.2))) _)

theorem waveTwo_bound (hp : 0 < p) (hp2 : p < 2) (T : ℝ) : waveTwo.SliceBound p T := by
  refine ⟨ENNReal.ofReal ((2 * π) ^ (1-p) * (T ^ (2-p) / (2-p))),
    ENNReal.ofReal_ne_top, ?_⟩
  intro a ha s hs
  have hr := sub_pos.mpr hs.2
  simp_rw [waveTwo_slice a hs.1]
  unfold cost
  rw [lintegral_sub_right_eq_self (fun y => ‖greenTwo (a.1 - s) y‖ₑ ^ p)]
  refine (greenTwo_mass hp hp2 hr).le.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hr.le ((sub_le_self _ hs.1.le).trans ha.2) (sub_nonneg.mpr hp2.le))
    (sub_nonneg.mpr hp2.le)) (by positivity)

end WavePLC
