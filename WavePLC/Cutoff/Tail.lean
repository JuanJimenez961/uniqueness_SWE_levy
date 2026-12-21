module

public import WavePLC.Cutoff.Admissible

@[expose] public section

/-!
# The deleted sum

On a finite-volume support, the deleted points are finite in number.
Even if the expected absolute value of their marks is infinite, the
deleted sum converges on almost every path.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω} {I J : Ω → ℝ} {a : Point d} {S : Set (Point d)}

private theorem chi_integrable {μ : Measure (Mark d)} (hH : ξ.Predictable H)
    (hm : MeasurableSet S) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) (ω : Ω)
    (hf : μ (S ×ˢ large n) ≠ ∞) :
    IntegrableOn (fun a => χ (jump H ω a)) (deleted d n) μ := by
  have hi : Integrable ((S ×ˢ large n).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_indicator_iff (hm.prod (large_meas n))).mpr (integrableOn_const hf)
  refine hi.integrableOn.mono' (measurable_χ.comp (hH.jump.path ω)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (deleted_meas d n)] with z hz
  by_cases hy : z.1 ∈ S
  · rw [indicator_of_mem (show z ∈ S ×ˢ large n from ⟨hy,hz⟩),Real.norm_eq_abs]
    exact abs_χ_le_one _
  · simp [jump,hs ω z.1 hy,χ,hy]

theorem chi_tail (hH : ξ.Predictable H) (hn : 1 ≤ n)
    (hm : MeasurableSet S) (hf : base d S ≠ ∞) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0)
    (ω : Ω) : IntegrableOn (fun a => χ (jump H ω a)) (deleted d n) ξ.intensity := by
  let _ := ξ.sigmaFinite
  apply chi_integrable hH hm hs ω
  rw [Noise.intensity,Measure.prod_prod]
  exact ENNReal.mul_ne_top hf (large_fin ξ hn)

theorem deleted_integrable (hH : ξ.Predictable H) (ha : ξ.admissible H)
    (hn : 1 ≤ n) (hm : MeasurableSet S) (hp : ∀ y ∈ S, 0 < y.1)
    (hf : base d S ≠ ∞) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) :
    ∀ᵐ ω ∂P, IntegrableOn (jump H ω) (deleted d n) (ξ.N ω) := by
  let _ := ξ.sigmaFinite
  have hfin : ξ.intensity (S ×ˢ large n) ≠ ∞ := by
    rw [Noise.intensity,Measure.prod_prod]
    exact ENNReal.mul_ne_top hf (large_fin ξ hn)
  filter_upwards [ξ.ae_nat_count (hm.prod (large_meas n)) (fun a h => hp a.1 h.1) hfin,
    hH.finite ha] with ω hw hω
  obtain ⟨k,hk⟩ := hw
  have hc := chi_integrable hH hm hs ω (hk.trans_ne (ENNReal.natCast_ne_top k))
  have hs' : IntegrableOn (fun a => above 0 (jump H ω a)) (deleted d n) (ξ.N ω) :=
    (hω.2 0).1.integrableOn
  have he : jump H ω = fun a => above 0 (jump H ω a) + χ (jump H ω a) := by
    funext a
    by_cases h : |jump H ω a| ≤ 1
    · simp [above,χ,h,h.not_gt]
    · simp [above,χ,h,not_le.mp h]
  exact he.symm ▸ hs'.add hc

private theorem tail_limit {μ : Measure (Mark d)} {f : Mark d → ℝ} (hf : Measurable f)
    (hi : IntegrableOn f (deleted d n) μ) :
    Tendsto (fun j => ∫ a in deleted d n, above j (f a) ∂μ)
      atTop (𝓝 (∫ a in deleted d n, f a ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun a => ‖f a‖)
    (fun j => ((measurable_above j).comp hf).aestronglyMeasurable)
    hi.norm (fun j => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · unfold above
    split <;> simp
  · exact tendsto_const_nhds.congr' ((eventually_above (f a)).mono fun _ h => h.symm)

private theorem chi_limit {μ : Measure (Mark d)} {f : Mark d → ℝ} (hf : Measurable f)
    (hi : IntegrableOn (fun a => χ (f a)) (deleted d n) μ) :
    Tendsto (fun j => ∫ a in deleted d n, χ (above j (f a)) ∂μ)
      atTop (𝓝 (∫ a in deleted d n, χ (f a) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun a => ‖χ (f a)‖)
    (fun j => (measurable_χ.comp ((measurable_above j).comp hf)).aestronglyMeasurable)
    hi.norm (fun j => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
  · unfold above
    split <;> simp [χ]
  · exact tendsto_const_nhds.congr' ((eventually_above (f a)).mono
      fun _ h => congrArg χ h.symm)

theorem difference_limit (hH : ξ.Predictable H) (ha : ξ.admissible H)
    (hn : 1 ≤ n) (hm : MeasurableSet S) (hp : ∀ y ∈ S, 0 < y.1)
    (hf : base d S ≠ ∞) (hs : ∀ ω y, y ∉ S → H (y,ω) = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun j => (ξ.approx H j ω) - (trim ξ n).approx H j ω)
      atTop (𝓝 (∫ a in deleted d n, jump H ω a ∂ξ.N ω)) := by
  let _ := ξ.sigmaFinite
  have ht := (trim_predictable ξ n H).mpr hH
  filter_upwards [deleted_integrable hH ha hn hm hp hf hs,hH.finite ha,
    ht.finite ((admissible_iff ξ hn hm hf hs).mpr ha)] with ω hi hω htω
  have hc := chi_tail hH hn hm hf hs ω
  have hd : (∫ y, ξ.drift (H (y,ω)) ∂base d) -
      (∫ y, (trim ξ n).drift (H (y,ω)) ∂base d) =
      ∫ a in deleted d n, χ (jump H ω a) ∂ξ.intensity := by
    rw [← integral_sub hω.1 htω.1]
    simp_rw [drift_trim ξ hn]
    unfold IntegrableOn at hc
    unfold deleted at hc ⊢
    rw [← product_restrict] at hc ⊢
    exact (integral_prod _ hc).symm
  have hl := (tendsto_const_nhds (x := ∫ a in deleted d n, χ (jump H ω a) ∂ξ.intensity)).add
    (tail_limit (hH.jump.path ω) hi)
  have hlim := hl.sub (chi_limit (hH.jump.path ω) hc)
  rw [add_sub_cancel_left] at hlim
  apply hlim.congr
  intro j
  have hN := integral_add_compl (deleted_meas d n) (hω.2 j).1
  have hμ := integral_add_compl (deleted_meas d n) (hω.2 j).2
  unfold Noise.approx
  rw [trim_intensity,← hN,← hμ,← hd]
  change _ = _ - (_ + (∫ a in (deleted d n)ᶜ, above j (H (a.1,ω) * a.2) ∂ξ.N ω) - _)
  unfold jump
  ring

end WavePLC.Cutoff
