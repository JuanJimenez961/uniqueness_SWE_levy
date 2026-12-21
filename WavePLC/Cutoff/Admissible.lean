module

public import WavePLC.Cutoff.Noise

@[expose] public section

/-!
# Integrability is unchanged on a set of finite volume

The transformed drift changes by the integral of χ(hz) over the deleted
marks. Both that term and the change in the capped squares are bounded
by the intensity of the deleted marks, independently of h.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}

theorem drift_trim (ξ : Noise d P) (hn : 1 ≤ n) (r : ℝ) :
    ξ.drift r - (trim ξ n).drift r = ∫ z in large n, χ (r*z) ∂ξ.ν := by
  have hc := integral_add_compl (large_meas n) (ξ.drift_integrable r)
  have he : (∫ z in large n, χ (r*z) - r * χ z ∂ξ.ν) =
      ∫ z in large n, χ (r*z) ∂ξ.ν := by
    apply setIntegral_congr_fun (large_meas n)
    intro z hz
    have hz' : ¬ |z| ≤ 1 := not_le.mpr (lt_of_le_of_lt
      (show (1:ℝ) ≤ n by exact_mod_cast hn) hz)
    simp [χ,hz']
  rw [he] at hc
  change (ξ.b*r + ∫ z, χ (r*z) - r * χ z ∂ξ.ν) -
    (ξ.b*r + ∫ z in (large n)ᶜ, χ (r*z) - r * χ z ∂ξ.ν) = _
  rw [← hc]
  ring

theorem characteristic_bounds (ξ : Noise d P) (hn : 1 ≤ n) (r : ℝ) :
    ξ.characteristic r ≤ (trim ξ n).characteristic r + 2 * ξ.ν (large n) ∧
    (trim ξ n).characteristic r ≤ ξ.characteristic r + 2 * ξ.ν (large n) := by
  have ht : ‖ξ.drift r - (trim ξ n).drift r‖ₑ ≤ ξ.ν (large n) := by
    rw [drift_trim ξ hn]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← setLIntegral_one (μ := ξ.ν) (large n)]
    exact lintegral_mono fun z => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_one.mpr (abs_χ_le_one _)
  have hd (x y : ℝ) (hxy : ‖x-y‖ₑ ≤ ξ.ν (large n)) :
      ‖x‖ₑ ≤ ‖y‖ₑ + ξ.ν (large n) := by
    simpa only [add_sub_cancel] using
      (eNorm_add_le y (x-y)).trans (add_le_add le_rfl hxy)
  have hs : scaledMoment ξ.ν 2 r ≤
      scaledMoment (trim ξ n).ν 2 r + ξ.ν (large n) := by
    unfold scaledMoment
    rw [← lintegral_add_compl _ (large_meas n),add_comm]
    refine add_le_add le_rfl ?_
    rw [← setLIntegral_one (μ := ξ.ν) (large n)]
    exact lintegral_mono fun _ => ENNReal.rpow_le_one (min_le_left _ _) (by norm_num)
  have hl : scaledMoment (trim ξ n).ν 2 r ≤ scaledMoment ξ.ν 2 r + ξ.ν (large n) :=
    le_trans (setLIntegral_le_lintegral _ _) le_self_add
  unfold Noise.characteristic
  rw [two_mul,add_add_add_comm,add_add_add_comm (‖ξ.drift r‖ₑ)]
  exact ⟨add_le_add (hd _ _ ht) hs,add_le_add (hd _ _ (by rw [eNorm_sub_rev]; exact ht)) hl⟩

theorem admissible_le {Z : Noise d P} {C : ℝ≥0∞} (hc : C ≠ ∞)
    (hb : ∀ r, Z.characteristic r ≤ ξ.characteristic r + C)
    (hm : MeasurableSet S) (hf : base d S ≠ ∞)
    (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) (h : ξ.admissible H) : Z.admissible H := by
  filter_upwards [h] with ω hw
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hw,ENNReal.mul_ne_top hc hf⟩)
  rw [← lintegral_indicator_const hm,← lintegral_add_right _ (measurable_const.indicator hm)]
  apply lintegral_mono
  intro y
  dsimp only
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact hb _
  · simp [hs ω y hy,Z.characteristic_zero]

theorem admissible_iff (ξ : Noise d P) (hn : 1 ≤ n) (hm : MeasurableSet S)
    (hf : base d S ≠ ∞) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) :
    (trim ξ n).admissible H ↔ ξ.admissible H := by
  have hc : 2 * ξ.ν (large n) ≠ ∞ := ENNReal.mul_ne_top (by finiteness) (large_fin ξ hn)
  exact ⟨admissible_le hc (fun r => (characteristic_bounds ξ hn r).1) hm hf hs,
    admissible_le hc (fun r => (characteristic_bounds ξ hn r).2) hm hf hs⟩

end WavePLC.Cutoff
