module

public import WavePLC.High.Past

@[expose] public section

/-!
# A predictable factor for the square estimate

The stochastic term contains an integral over the strict past. Its
predictable representative must agree at the jump locations as well.
Here this follows by ordinary dominated convergence on each good path.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {K : ℝ≥0∞} {J : RF d Ω}

private theorem prior_limit (hR : ξ.RealPredictable R) {ω : Ω} {μ : Measure (Mark d)}
    (hi : Integrable (R ω) μ) {t : ℝ} {u : ℕ → ℝ}
    (hu : ∀ n, u n < t ∧ t - 1 / ((n:ℝ)+1) < u n) :
    Tendsto (fun n => ∫ a, prior R (u n) ω a ∂μ) atTop (𝓝 (∫ a, prior R t ω a ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun a => ‖R ω a‖)
    (fun n => ((prior_pred hR (u n)).path ω).aestronglyMeasurable) hi.norm
    (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · by_cases ha : clockTime a < u n <;> simp [prior,mask,ha]
  · apply tendsto_const_nhds.congr'
    by_cases ha : clockTime a < t
    · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds (sub_pos.mpr ha))] with n hn
      have he : clockTime a < u n := by linarith [(hu n).2]
      simp [prior,mask,ha,he]
    · exact Eventually.of_forall fun n => by
        have he : ¬clockTime a < u n := fun h => ha (h.trans (hu n).1)
        simp [prior,mask,ha,he]

def Represents (ξ : Noise d P) (R : MarkField d Ω) (J : RF d Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ a, J (a,ω) = ξ.centered (prior R a.1) ω

open TopologicalSpace in
theorem prior_version (hw : Window ξ W) (hR : ξ.RealPredictable R)
    (h : Test W K R) (hk : K ≠ ∞) :
    ∃ J, ξ.Predictable J ∧ Represents ξ R J := by
  choose i hi hlag using lag_indices d
  let X : ℕ → RF d Ω := fun j z =>
    if (denseSeq ℝ≥0 j:ℝ) < z.1.1 then ξ.centered (prior R (denseSeq ℝ≥0 j)) z.2 else 0
  have hX (j : ℕ) : ξ.Predictable (X j) :=
    predictable_after (prior_adapted hw hR h hk (denseSeq ℝ≥0 j))
  let Y : ℕ → RF d Ω := fun n z => X (i n z.1) z
  refine ⟨pointLimit Y,predictable_limit (fun n => predictable_select hX (hi n)),?_⟩
  have hf := h.first hw hk
  filter_upwards [hR.integrable_sample hf,hR.integrable_path hf] with ω hN hμ
  intro a
  apply Tendsto.liminf_eq
  by_cases ht : 0 < a.1
  · let u := fun n => (denseSeq ℝ≥0 (i n a):ℝ)
    have hu (n) : u n < a.1 ∧ a.1 - 1 / ((n:ℝ)+1) < u n := hlag n a ht
    refine ((prior_limit hR hN hu).sub (prior_limit hR hμ hu)).congr ?_
    intro n
    have hh : (denseSeq ℝ≥0 (i n a):ℝ) < a.1 := (hu n).1
    simp [Y,X,hh,u,Noise.centered]
  · have he : prior R a.1 ω = 0 := by
      funext b
      by_cases hb : clockTime b < a.1
      · have hout : b ∉ W := fun hn => ht ((hw.pos b hn).trans hb)
        simp [prior,mask,hb,h.support ω b hout]
      · simp [prior,mask,hb]
    have hz : ξ.centered (prior R a.1) ω = 0 := by simp [Noise.centered,he]
    rw [hz]
    apply tendsto_const_nhds.congr
    intro n
    have hh : ¬(denseSeq ℝ≥0 (i n a):ℝ) < a.1 := fun hq =>
      ht ((denseSeq ℝ≥0 (i n a)).coe_nonneg.trans_lt hq)
    simp [X,Y,hh]

def mixed (R : MarkField d Ω) (J : RF d Ω) : MarkField d Ω :=
  fun ω a => R ω a * J (a.1,ω)

def squared (R : MarkField d Ω) : MarkField d Ω :=
  fun ω a => R ω a ^ 2

theorem mixed_pred (hR : ξ.RealPredictable R) (hJ : ξ.Predictable J) :
    ξ.RealPredictable (mixed R J) :=
  ⟨hR.measurable.mul (hJ.measurable.comp (measurable_snd.fst.prodMk measurable_fst)),
    hR.predictable.mul (hJ.predictable.comp measurable_fst)⟩

theorem squared_pred (hR : ξ.RealPredictable R) : ξ.RealPredictable (squared R) :=
  hR.realtest (f := fun x => x ^ 2) (by fun_prop)

omit [MeasurableSpace Ω] in
theorem Test.square (h : Test W K R) : Test W (K ^ 2) (squared R) := by
  constructor
  · intro ω a
    rw [squared,eNorm_pow]
    exact pow_le_pow_left' (h.bound ω a) _
  · intro ω a ha
    simp [squared,h.support ω a ha]

theorem mixed_first (hR : ξ.RealPredictable R) (hw : Window ξ W) (h : Test W K R) (hk : K ≠ ∞)
    (hj : Represents ξ R J) :
    (∫⁻ ω, ∫⁻ a, ‖mixed R J ω a‖ₑ ∂ξ.intensity ∂P) ≠ ∞ := by
  have hc : (∫⁻ ω, crude ξ W K ω ∂P) ≠ ∞ := by
    simpa using crude_fin hw hk zero_lt_one
  have hf : (∫⁻ ω, crude ξ W K ω * (K * ξ.intensity W) ∂P) ≠ ∞ := by
    rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top hk hw.fin)]
    exact ENNReal.mul_ne_top hc (ENNReal.mul_ne_top hk hw.fin)
  apply ne_top_of_le_ne_top hf
  apply lintegral_mono_ae
  filter_upwards [hj] with ω hω
  refine le_trans ?_ (mul_le_mul_right (h.norm_integral ω hw.meas ξ.intensity) _)
  rw [← lintegral_const_mul _ (hR.path ω).eNorm]
  · apply lintegral_mono
    intro a
    dsimp only
    rw [mixed,eNorm_mul,hω,mul_comm]
    exact mul_le_mul_left ((h.masked _).crude_bound hw ω) _

/-- The pathwise square bound, with a centered integral as the last
term after moving the compensator to the right. -/
theorem square_bound (hw : Window ξ W) (hR : ξ.RealPredictable R)
    (h : Test W K R) (hk : K ≠ ∞) (hj : Represents ξ R J) :
    ∀ᵐ ω ∂P, ξ.centered R ω ^ 2 ≤
      2 * ξ.centered (mixed R J) ω +
        (ξ.centered (squared R) ω + ∫ a, squared R ω a ∂ξ.intensity) := by
  have hf := h.first hw hk
  have hf2 := h.square.first hw (ENNReal.pow_ne_top hk)
  filter_upwards [hj,hw.sample_fin,hw.simple_times,hR.integrable_sample hf,
    hR.integrable_path hf,(squared_pred hR).integrable_sample hf2]
    with ω hω hn hs hN hμ h2
  let _ := isFiniteMeasure_restrict.mpr hn
  let _ := isFiniteMeasure_restrict.mpr hw.fin
  have he (a : Mark d) : Square.left clockTime (R ω) ((ξ.N ω).restrict W) a -
      Square.left clockTime (R ω) (ξ.intensity.restrict W) a = J (a.1,ω) := by
    rw [hω]
    have ht := (h.masked {b | clockTime b < clockTime a}).support ω
    unfold Square.left Noise.centered
    erw [setIntegral_eq_integral_of_forall_compl_eq_zero ht,
      setIntegral_eq_integral_of_forall_compl_eq_zero ht]
    rfl
  have hb := Square.compensated_square (measurable_clockTime d) hN.integrableOn
    hμ.integrableOn h2.integrableOn hs (Window.diffuse ξ W)
  simp_rw [he] at hb
  have ht (a : Mark d) (ha : a ∉ W) : R ω a * J (a.1,ω) = 0 := by
    rw [h.support ω a ha,zero_mul]
  erw [setIntegral_eq_integral_of_forall_compl_eq_zero (h.support ω),
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.support ω),
    setIntegral_eq_integral_of_forall_compl_eq_zero ht,
    setIntegral_eq_integral_of_forall_compl_eq_zero ht,
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.square.support ω)] at hb
  unfold Noise.centered
  rw [sub_add_cancel]
  exact hb

end WavePLC.High
