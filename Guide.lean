import WavePLC

/-!
# Reading the past light-cone proof

Run `lake env lean Guide.lean` after building WavePLC. See LEAN_GUIDE.md.
Each #check displays a complete statement. The two examples below show
how to use the main theorems without adding hypotheses to the noise.
-/

open MeasureTheory LevyIntegration WavePLC
open scoped ENNReal NNReal

-- The mild equation and the two moment classes in the statement.
#check WavePLC.DaniellMild
#check WavePLC.InClass
#check WavePLC.OnDomains
#check WavePLC.Modification

-- Theorem 3.1 in the two dimensions.
#check WavePLC.SPA.theorem_3_1a
#check WavePLC.SPA.theorem_3_1b

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {T : ℝ} {σ : ℝ → ℝ} {L : ℝ≥0}

-- One solution has both stopped moment bounds on the line.
-- The last component uses uniqueness at the second moment.
example (Z : Noise 1 P) (hT : 0 < T) {u₀ v₀ : Space 1 → ℝ}
    (h₀ : DataOne u₀ v₀) (hl : LipschitzWith L σ) :
    ∃ u : RF 1 Ω,
      DaniellMild Z greenOne (free greenOne u₀ v₀) σ T u ∧
      InClass Z T 2 u ∧ InClass Z T 4 u ∧
      ∀ v, DaniellMild Z greenOne (free greenOne u₀ v₀) σ T v →
        InClass Z T 2 v → Modification P T u v := by
  obtain ⟨u, hu, _, bounds, unique⟩ := SPA.theorem_3_1a Z hT h₀ hl
  refine ⟨u, hu, bounds 2 le_rfl, bounds 4 (by norm_num), ?_⟩
  intro v hv hv₂
  exact unique v hv hv₂.domains

-- In the plane choose p = 1. A finite small-jump first moment is
-- required. The implication whose premise is 1 < 1 is automatic.
example (Z : Noise 2 P) (hT : 0 < T) {u₀ v₀ : Space 2 → ℝ}
    (h₀ : DataTwo u₀ v₀) (hl : LipschitzWith L σ)
    (hm : smallMoment Z.ν 1 ≠ ∞) :
    ∃ u : RF 2 Ω,
      DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T u ∧
      InClass Z T 1 u ∧
      ∀ v, DaniellMild Z greenTwo (free greenTwo u₀ v₀) σ T v →
        OnDomains Z T 1 v → Modification P T u v := by
  obtain ⟨u, hu, _, bound, unique⟩ :=
    SPA.theorem_3_1b Z hT h₀ hl zero_lt_one (by norm_num) hm
      (fun h => (lt_irrefl _ h).elim)
  exact ⟨u, hu, bound, unique⟩

end

-- Remark 3.2, Theorem 3.3 and the conditional comparison in Remark 3.4.
#check WavePLC.SPA.remark_3_2_one
#check WavePLC.SPA.remark_3_2_two
#check WavePLC.SPA.theorem_3_3_one
#check WavePLC.SPA.theorem_3_3_two
#check WavePLC.SPA.remark_3_4_one
#check WavePLC.SPA.remark_3_4_two

-- Predictability and the fixed-time stopping argument.
#check WavePLC.chong_lemma_6_2
#check WavePLC.Appendix.stop_at_input
#check WavePLC.Appendix.stopped_mean_limit
#check WavePLC.Appendix.remove_stopping
#check WavePLC.Appendix.local_identity

-- Inspect the logical dependencies for the four main cases.
#print axioms WavePLC.SPA.theorem_3_1a
#print axioms WavePLC.SPA.theorem_3_1b
#print axioms WavePLC.SPA.theorem_3_3_one
#print axioms WavePLC.SPA.theorem_3_3_two
