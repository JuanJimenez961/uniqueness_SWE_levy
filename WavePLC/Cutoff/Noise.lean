module

public import WavePLC.FirstJump

@[expose] public section

/-!
# Deleting marks larger than N

We restrict both the Poisson measure and its intensity on the original
probability space. This gives a second Lévy basis on the same filtration.
All its noise assumptions, including the conditional count law, are checked.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}

def deleted (d n : ℕ) : Set (Mark d) := Prod.snd ⁻¹' large n

theorem deleted_meas (d n : ℕ) : MeasurableSet (deleted d n) :=
  (large_meas n).preimage measurable_snd

theorem product_restrict (ξ : Noise d P) (B : Set ℝ) :
    (base d).prod (ξ.ν.restrict B) = ξ.intensity.restrict (Prod.snd ⁻¹' B) := by
  let _ := ξ.sigmaFinite
  simpa only [Measure.restrict_univ,univ_prod,Noise.intensity] using
    Measure.prod_restrict (μ := base d) (ν := ξ.ν) univ B

def trim (ξ : Noise d P) (n : ℕ) : Noise d P where
  isProbability := ξ.isProbability
  ν := ξ.ν.restrict (large n)ᶜ
  b := ξ.b
  sigmaFinite := by let _ := ξ.sigmaFinite; infer_instance
  noZero := bot_unique ((Measure.restrict_le_self _).trans ξ.noZero.le)
  levy := ne_top_of_le_ne_top ξ.levy (setLIntegral_le_lintegral _ _)
  F := ξ.F
  complete := ξ.complete
  rightContinuous := ξ.rightContinuous
  N := fun ω => (ξ.N ω).restrict (deleted d n)ᶜ
  measurable := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp_rw [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter (deleted_meas d n).compl)).comp ξ.measurable
  positiveTimes := by
    filter_upwards [ξ.positiveTimes] with ω hw
    exact bot_unique ((Measure.restrict_le_self _).trans hw.le)
  adapted := by
    intro t B hB h
    simp_rw [Measure.restrict_apply hB]
    exact ξ.adapted t _ (hB.inter (deleted_meas d n).compl) (fun a ha => h a ha.1)
  future := by
    intro s A hA m B hB hd ht hf k
    have he (i : Fin m) : ((base d).prod (ξ.ν.restrict (large n)ᶜ)) (B i) =
        ξ.intensity (B i ∩ (deleted d n)ᶜ) := by
      rw [product_restrict,Measure.restrict_apply (hB i)]
      rfl
    simp_rw [he] at hf ⊢
    simp_rw [Measure.restrict_apply (hB _)]
    exact ξ.future s A hA m (fun i => B i ∩ (deleted d n)ᶜ)
      (fun i => (hB i).inter (deleted_meas d n).compl)
      (fun i j hij => (hd hij).mono inter_subset_left inter_subset_left)
      (fun i a ha => ht i a ha.1) hf k

theorem trim_intensity (ξ : Noise d P) (n : ℕ) :
    (trim ξ n).intensity = ξ.intensity.restrict (deleted d n)ᶜ :=
  product_restrict ξ (large n)ᶜ

theorem trim_predictable (ξ : Noise d P) (n : ℕ) (H : RF d Ω) :
    (trim ξ n).Predictable H ↔ ξ.Predictable H :=
  ⟨fun h => ⟨h.measurable,h.predictable⟩,fun h => ⟨h.measurable,h.predictable⟩⟩

theorem small_unchanged (h : SmallJumps ξ p) (hn : 1 ≤ n) :
    SmallJumps (trim ξ n) p := by
  let B := {z : ℝ | |z| ≤ 1}
  have hm : MeasurableSet B := measurableSet_le continuous_abs.measurable measurable_const
  have hs : B ⊆ (large n)ᶜ := fun z hz =>
    not_lt_of_ge (le_trans hz (show (1:ℝ) ≤ n by exact_mod_cast hn))
  have he : (trim ξ n).ν.restrict B = ξ.ν.restrict B := by
    change (ξ.ν.restrict (large n)ᶜ).restrict B = _
    rw [Measure.restrict_restrict hm,inter_eq_left.mpr hs]
  refine ⟨h.pos,h.le_two,?_,?_⟩
  · change (∫⁻ z in B, ‖z‖ₑ ^ p ∂(trim ξ n).ν) ≠ ∞
    rw [he]
    exact h.finite
  · intro hp
    change ξ.b = ∫ z in B, z ∂(trim ξ n).ν
    rw [he]
    exact h.drift hp

theorem tau_trim (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) (ω : Ω) :
    tau (trim ξ n) D T n ω = ⊤ := by
  have hz : (trim ξ n).N ω (bigWindow D T n) = 0 := by
    change (ξ.N ω).restrict (deleted d n)ᶜ (bigWindow D T n) = _
    rw [Measure.restrict_apply (bigWindow_meas _ _ _)]
    have he : bigWindow D T n ∩ (deleted d n)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h.2 h.1.2
    rw [he,measure_empty]
  refine top_unique (le_sInf ?_)
  rintro _ ⟨r,rfl,hr⟩
  exact (hr.ne' (measure_mono_null inter_subset_left hz)).elim

end WavePLC.Cutoff
