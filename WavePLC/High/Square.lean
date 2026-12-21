module

public import WavePLC.High.Count

@[expose] public section

/-!
# The square of a finite compensated integral

This is a deterministic Fubini argument. Products at different times are
ordered by their time coordinates. Only the counting measure can contribute
on the diagonal. A unit bound on each time slice suffices for the inequality.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

namespace Square

variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A} [IsFiniteMeasure μ]
  [IsFiniteMeasure ν] {r f : A → ℝ}

def left (r f : A → ℝ) (μ : Measure A) (x : A) :=
  ∫ y, {z | r z < r x}.indicator f y ∂μ

private def early (r f : A → ℝ) :=
  {z : A × A | r z.2 < r z.1}.indicator (fun z => f z.1 * f z.2)

private def same (r f : A → ℝ) :=
  {z : A × A | r z.2 = r z.1}.indicator (fun z => f z.1 * f z.2)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem early_int (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable (early r f) (μ.prod ν) :=
  (hμ.mul_prod hν).indicator (measurableSet_lt (hr.comp measurable_snd) (hr.comp measurable_fst))

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem same_int (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable (same r f) (μ.prod ν) :=
  (hμ.mul_prod hν).indicator (measurableSet_eq_fun (hr.comp measurable_snd) (hr.comp measurable_fst))

omit [MeasurableSpace A] in
private theorem split (r f : A → ℝ) (z : A × A) :
    f z.1 * f z.2 = early r f z + early r f z.swap + same r f z := by
  rcases lt_trichotomy (r z.2) (r z.1) with h | h | h
  · simp [early,same,h,h.not_gt,h.ne]
  · simp [early,same,h]
  · simp [early,same,h,h.not_gt,h.ne',mul_comm]

private theorem left_integral (r f : A → ℝ) (μ : Measure A) (x : A) :
    (∫ y, early r f (x,y) ∂μ) = f x * left r f μ x := by
  rw [left,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases h : r y < r x <;> simp [early,h]

omit [IsFiniteMeasure μ] in
theorem left_integrable (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν) :
    Integrable (fun x => f x * left r f ν x) μ := by
  simp_rw [← left_integral]
  exact (early_int hr hμ hν).integral_prod_left

private theorem product (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν) :
    (∫ x, f x ∂μ) * (∫ x, f x ∂ν) =
      (∫ x, f x * left r f ν x ∂μ) + (∫ x, f x * left r f μ x ∂ν) +
        ∫ z, same r f z ∂μ.prod ν := by
  have hi := early_int hr hμ hν
  have hj' : Integrable (fun z : A × A => early r f z.swap) (μ.prod ν) :=
    (early_int hr hν hμ).swap
  rw [← integral_prod_mul]
  simp_rw [split r f]
  have ha : Integrable (fun z => early r f z + early r f z.swap) (μ.prod ν) := hi.add hj'
  rw [integral_add ha (same_int hr hμ hν),integral_add hi hj',integral_prod_swap,
    integral_prod _ hi, integral_prod _ (early_int hr hν hμ)]
  simp only [left_integral]

theorem product_diffuse (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν)
    (hd : ∀ t, ν {y | r y = t} = 0) :
    (∫ x, f x ∂μ) * (∫ x, f x ∂ν) =
      (∫ x, f x * left r f ν x ∂μ) + (∫ x, f x * left r f μ x ∂ν) := by
  rw [product hr hμ hν,integral_prod _ (same_int hr hμ hν)]
  have hz (x : A) : (∫ y, same r f (x,y) ∂ν) = 0 := by
    change (∫ y, {y | r y = r x}.indicator (fun y => f x * f y) y ∂ν) = 0
    rw [integral_indicator (measurableSet_eq_fun hr measurable_const),setIntegral_measure_zero _ (hd _)]
  simp [hz]

private theorem same_bound (hr : Measurable r) (hμ : Integrable f μ)
    (h2 : Integrable (fun x => f x ^ 2) μ) (hs : ∀ t, μ {y | r y = t} ≤ 1) :
    (∫ z, same r f z ∂μ.prod μ) ≤ ∫ x, f x ^ 2 ∂μ := by
  let S := {z : A × A | r z.2 = r z.1}
  have hm : MeasurableSet S := measurableSet_eq_fun (hr.comp measurable_snd) (hr.comp measurable_fst)
  let g := S.indicator (fun z => f z.1 ^ 2)
  have hg : Integrable g (μ.prod μ) := (h2.comp_fst μ).indicator hm
  have hgs : Integrable (fun z : A × A => g z.swap) (μ.prod μ) :=
    hg.swap
  have ha : (∫ z, g z ∂μ.prod μ) ≤ ∫ x, f x ^ 2 ∂μ := by
    rw [integral_prod _ hg]
    apply integral_mono hg.integral_prod_left h2
    intro x
    change (∫ y, {y | r y = r x}.indicator (fun _ => f x ^ 2) y ∂μ) ≤ f x ^ 2
    rw [integral_indicator (measurableSet_eq_fun hr measurable_const), setIntegral_const,
      smul_eq_mul,Measure.real]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hs (r x)))
  have he : (∫ z, g z.swap ∂μ.prod μ) = ∫ z, g z ∂μ.prod μ := integral_prod_swap g
  have hb : (∫ z, 2 * same r f z ∂μ.prod μ) ≤ ∫ z, g z + g z.swap ∂μ.prod μ := by
    refine integral_mono ((same_int hr hμ hμ).const_mul _) (hg.add hgs) ?_
    intro z
    by_cases h : r z.2 = r z.1
    · simp only [same,g,S,indicator,mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap,h,↓reduceIte]
      nlinarith [sq_nonneg (f z.1 - f z.2)]
    · simp [same,g,S,h,Ne.symm h]
  rw [integral_const_mul,integral_add hg hgs,he] at hb
  linarith

theorem compensated_square (hr : Measurable r) (hμ : Integrable f μ) (hν : Integrable f ν)
    (h2 : Integrable (fun x => f x ^ 2) μ)
    (hs : ∀ t, μ {y | r y = t} ≤ 1) (hd : ∀ t, ν {y | r y = t} = 0) :
    ((∫ x, f x ∂μ) - ∫ x, f x ∂ν)^2 ≤
      2 * ((∫ x, f x * (left r f μ x - left r f ν x) ∂μ) -
        ∫ x, f x * (left r f μ x - left r f ν x) ∂ν) + ∫ x, f x ^ 2 ∂μ := by
  simp_rw [mul_sub (f _)]
  rw [integral_sub (left_integrable hr hμ hμ) (left_integrable hr hμ hν),
      integral_sub (left_integrable hr hν hμ) (left_integrable hr hν hν)]
  nlinarith only [product hr hμ hμ, same_bound hr hμ h2 hs, product_diffuse hr hμ hν hd,
    product_diffuse hr hν hν hd]

end Square
end WavePLC.High
