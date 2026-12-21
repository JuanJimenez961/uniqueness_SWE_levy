module

public import WavePLC.High.Square
public import WavePLC.Versions

@[expose] public section

/-!
# The integral strictly before a jump

Approximation from the left gives **one** full probability event on which
the formula holds at every time. This allows evaluation at Poisson points.
The endpoint measurability argument uses the adapted counts of
`LevyIntegration.Process.Adapted`, now with a general marked integrand.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {K : ℝ≥0∞}

def mask (R : MarkField d Ω) (B : Set (Mark d)) : MarkField d Ω :=
  fun ω => B.indicator (R ω)

theorem mask_predictable (hR : ξ.RealPredictable R) {B : Set (Mark d)}
    (hB : MeasurableSet B) : ξ.RealPredictable (mask R B) := by
  refine ⟨hR.measurable.indicator (hB.preimage measurable_snd), ?_⟩
  have hm := hR.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ), ← BorelSpace.measurable_eq (α := Space d)] at hm ⊢
  let : MeasurableSpace (ℝ≥0 × Ω) := ξ.F.predictable
  have ht : Measurable (fun z : ((ℝ≥0 × Ω) × Space d) × ℝ => (z.1.1.1 : ℝ)) :=
    measurable_coe_nnreal_real.comp (ξ.predictable_time.comp measurable_fst.fst)
  exact hm.indicator (hB.preimage ((ht.prodMk measurable_fst.snd).prodMk measurable_snd))

omit [MeasurableSpace Ω] in
theorem Test.masked (h : Test W K R) (B : Set (Mark d)) : Test W K (mask R B) := by
  constructor
  · intro ω a
    by_cases ha : a ∈ B
    · simpa [mask,ha] using h.bound ω a
    · simp [mask,ha]
  · intro ω a ha
    by_cases hb : a ∈ B <;> simp [mask,hb,h.support ω a ha]

def prior (R : MarkField d Ω) (t : ℝ) :=
  mask R {a | clockTime a < t}

theorem prior_pred (hR : ξ.RealPredictable R) (t : ℝ) :
    ξ.RealPredictable (prior R t) :=
  mask_predictable hR (measurableSet_lt (measurable_clockTime d) measurable_const)

omit [MeasurableSpace Ω] in
theorem prior_le (R : MarkField d Ω) (t : ℝ) (ω : Ω) (a : Mark d) :
    ‖prior R t ω a‖ₑ ≤ ‖R ω a‖ₑ := by
  by_cases ha : clockTime a < t <;> simp [prior,mask,ha]

omit [MeasurableSpace Ω] in
theorem prior_prior (R : MarkField d Ω) (s t : ℝ) :
    prior (prior R t) s = prior R (min s t) := by
  funext ω a
  by_cases hs : clockTime a < s <;> by_cases ht : clockTime a < t <;>
    simp [prior,mask,lt_min_iff,hs,ht]

private theorem mark_coord (ξ : Noise d P) :
    @Measurable (Ω × Mark d) ℝ (MeasurableSpace.generateFrom ξ.rectangles) (borel ℝ)
      (fun z => z.2.2) := by
  intro B hB
  apply MeasurableSpace.measurableSet_generateFrom
  rw [← BorelSpace.measurable_eq] at hB
  exact ⟨0,univ,Prod.snd ⁻¹' B,MeasurableSet.univ,hB.preimage measurable_snd,
    fun _ _ h => h,by ext; simp⟩

private theorem sample_adapted (hw : Window ξ W) (hR : ξ.RealPredictable R)
    (h : Test W K R) (hk : K ≠ ∞) (t : ℝ≥0) :
    Measurable[ξ.F t] (fun ω => ∫ a, prior R t ω a ∂ξ.N ω) := by
  let _ := ξ.complete
  let U := W ∩ {a | clockTime a < t}
  have hU : MeasurableSet U := hw.meas.inter
    (measurableSet_lt (measurable_clockTime d) measurable_const)
  have aux (g : ℝ → ℝ≥0∞) (hg : Measurable g) (h0 : g 0 = 0) :
      Measurable[ξ.F t] (fun ω => ∫⁻ a, g (prior R t ω a) ∂ξ.N ω) := by
    let f := fun z : Ω × Mark d => g (R z.1 (((z.2.1.1.toNNReal : ℝ),z.2.1.2),z.2.2))
    have hm : Measurable[MeasurableSpace.generateFrom ξ.rectangles] f :=
      (hR.test_enn hg).comp
        ((ξ.time_measurable.prodMk ξ.spatial_measurable).prodMk (mark_coord ξ))
    have he (ω : Ω) : (∫⁻ a, g (prior R t ω a) ∂ξ.N ω) = ∫⁻ a in U, f (ω,a) ∂ξ.N ω := by
      rw [← lintegral_indicator hU]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ U
      · have hh : 0 < a.1.1 := hw.pos a ha.1
        rw [indicator_of_mem ha]
        simp [prior,mask,ha.2,f,max_eq_left hh.le]
      rw [indicator_of_notMem ha]
      by_cases ht : clockTime a < t
      · simp [prior,mask,ht,h.support ω a (fun ha' => ha ⟨ha',ht⟩),h0]
      · simp [prior,mask,ht,h0]
    simp_rw [he]
    exact ξ.adapted_sum t hU (fun a ha => hw.pos a ha.1) (fun _ ha => ha.2.le) hm
  have hp := aux ENNReal.ofReal (by fun_prop) (by simp)
  have hn := aux (fun x => ENNReal.ofReal (-x)) (by fun_prop) (by simp)
  have hf := (prior_pred hR t).integrable_sample ((h.masked _).first hw hk)
  intro A hA
  apply Filtration.IsComplete.measurableSet_of_ae_eq
    ((hp.ennreal_toReal.sub hn.ennreal_toReal) hA) (μ := P)
  apply EventuallyEq.preimage
  filter_upwards [hf] with ω hω using integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω

private theorem intensity_adapted (hw : Window ξ W) (hR : ξ.RealPredictable R)
    (h : Test W K R) (t : ℝ≥0) :
    Measurable[ξ.F t] (fun ω => ∫ a, prior R t ω a ∂ξ.intensity) := by
  let c : ℝ → Iic t := fun s => ⟨min s.toNNReal t, min_le_right s.toNNReal t⟩
  have hc : Measurable c :=
    ((show Measurable (fun s : ℝ => s.toNNReal) by fun_prop).min measurable_const).subtype_mk
  let f := fun z : Ω × Mark d =>
    R z.1 ((((c z.2.1.1).val : ℝ),z.2.1.2),z.2.2)
  have hp := hR.predictable
  rw [← BorelSpace.measurable_eq (α := ℝ),← BorelSpace.measurable_eq (α := Space d)] at hp
  have mi := measurable_inclusion_predictable (𝓕 := ξ.F) (i := t)
  have hmw := hw.meas
  have hpw := hw.pos
  let : MeasurableSpace Ω := ξ.F t
  have mf : Measurable f := hp.comp (((mi.comp
    ((hc.comp measurable_snd.fst.fst).prodMk measurable_fst)).prodMk
      measurable_snd.fst.snd).prodMk measurable_snd.snd)
  let U := W ∩ {a | clockTime a < t}
  have hU : MeasurableSet U := hmw.inter
    (measurableSet_lt (measurable_clockTime d) measurable_const)
  have he : Function.uncurry (prior R t) = (Prod.snd ⁻¹' U).indicator f := by
    funext z
    rcases z with ⟨ω,a⟩
    by_cases ha : a ∈ U
    · have hc' : ((c a.1.1).val : ℝ) = a.1.1 := by
        dsimp only [c]
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (show a.1.1 ≤ (t:ℝ) from ha.2.le)),
          Real.coe_toNNReal a.1.1 (hpw a ha.1).le]
      rw [indicator_of_mem (show (ω,a) ∈ Prod.snd ⁻¹' U from ha)]
      simp [Function.uncurry,prior,mask,ha.2,f,hc']
    rw [indicator_of_notMem (show (ω,a) ∉ Prod.snd ⁻¹' U from ha)]
    by_cases ht : clockTime a < t
    · simp [Function.uncurry,prior,mask,ht,h.support ω a (fun ha' => ha ⟨ha',ht⟩)]
    · simp [Function.uncurry,prior,mask,ht]
  have hm : Measurable (Function.uncurry (prior R t)) := he.symm ▸
    mf.indicator (hU.preimage measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem prior_adapted (hw : Window ξ W) (hR : ξ.RealPredictable R)
    (h : Test W K R) (hk : K ≠ ∞) (t : ℝ≥0) :
    Measurable[ξ.F t] (ξ.centered (prior R t)) :=
  (sample_adapted hw hR h hk t).sub (intensity_adapted hw hR h t)

end WavePLC.High
