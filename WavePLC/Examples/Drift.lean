module

public import WavePLC.Statements

@[expose] public section

/-!
# A concrete noise with no jumps and unit drift

The elementary model is defined on a one-point probability space.
Its stochastic integral is exactly integration with respect to time
and space. It also provides an example with tied stopping times.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Examples

abbrev law : Measure Unit := Measure.dirac ()

private theorem poisson0 (n : ℕ) :
    poissonMeasure 0 {n} = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [poissonMeasure_singleton]
  | succ n => simp [poissonMeasure_singleton]

def driftOnly (d : ℕ) : Noise d law where
  isProbability := inferInstance
  ν := 0
  b := 1
  sigmaFinite := inferInstance
  noZero := by simp
  levy := by simp [jumpMoment]
  F := ⊤
  complete := by
    constructor
    intro s _ t
    exact (Set.toFinite s).measurableSet
  rightContinuous := ⟨le_top⟩
  N := fun _ => 0
  measurable := measurable_const
  positiveTimes := by simp
  adapted := by intros; exact measurable_const
  future := by
    intro s A _ n B _ _ _ _ k
    by_cases hk : ∀ i, k i = 0
    · simp [hk,poisson0]
    push Not at hk
    obtain ⟨i,hi⟩ := hk
    have he : {ω : Unit | ∀ j, (0 : Measure (Mark d)) (B j) = (k j : ℝ≥0∞)} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq,notMem_empty,iff_false]
      intro h
      exact hi (by simpa using (h i).symm)
    rw [he,inter_empty,measure_empty,Finset.prod_eq_zero (Finset.mem_univ i) (by simp [poisson0,hi]),
      mul_zero]

theorem clocks_tie {d : ℕ} (D : Domain d) (T : ℝ) (n : ℕ) (ω : Unit) :
    tau (driftOnly d) D T n ω = ⊤ := by
  simp [tau,first,driftOnly]

theorem unit_drift_integral {d : ℕ} {f : Point d → ℝ} (hf : Integrable f (base d)) :
    (driftOnly d).IsIntegral (fun z => f z.1) (fun _ => ∫ y, f y ∂base d) := by
  constructor
  · apply ae_of_all
    intro ω
    simpa [Noise.characteristic,Noise.drift,driftOnly,scaledMoment] using hf.hasFiniteIntegral.ne
  · have he : (driftOnly d).approx (fun z => f z.1) = fun _ _ => ∫ y, f y ∂base d := by
      funext n ω
      simp [Noise.approx,Noise.drift,Noise.intensity,driftOnly]
    rw [he]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => tendsto_const_nhds)

end WavePLC.Examples
