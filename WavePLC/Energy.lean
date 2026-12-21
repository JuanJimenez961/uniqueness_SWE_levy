module

public import WavePLC.Power

@[expose] public section

/-!
# From stopped moments to the full stochastic integral

The integrators in the Picard sequence are the original Lévy basis. A bound
on the stopped inputs proves admissibility before any output estimate is made.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {a : Point d} {H G : RF d Ω}

/-- The integrand at a is carried by its strict past cone. -/
def Causal (a : Point d) (H : RF d Ω) :=
  ∀ y ω, H (y,ω) ≠ 0 → Earlier y a

omit [MeasurableSpace Ω] in
theorem Causal.sub (h : Causal a H) (g : Causal a G) : Causal a (H - G) := by
  intro y ω hne
  by_cases hu : H (y,ω) = 0
  · exact g y ω (fun hv => hne (by simp [hu,hv]))
  · exact h y ω hu

omit [MeasurableSpace Ω] in
theorem Causal.support (h : Causal a H) (ha : a ∈ D.cone T) (ω : Ω) :
    ∀ y ∉ window D T, H (y,ω) = 0 := by
  intro y hy
  by_contra hne
  have he := h _ _ hne
  exact hy ⟨⟨he.1,he.lt.le.trans ha.1.2⟩,D.in_footprint (D.backward ha he)⟩

omit [MeasurableSpace Ω] in
theorem Causal.stopped (h : Causal a H) (τ : Clock Ω) : Causal a (Noise.stopAt τ H) := by
  intro y ω hne
  exact h y ω (fun he => hne ((indicator_apply_eq_self.mpr fun _ => he).trans he))

omit [MeasurableSpace Ω] in
theorem Causal.on_event (h : Causal a H) {ω : Ω} (hω : ω ∈ before τ a.1) (y : Point d) :
    Noise.stopAt τ H (y,ω) = H (y,ω) := by
  by_cases hz : H (y,ω) = 0
  · exact indicator_apply_eq_self.mpr fun _ => hz
  have he := h _ _ hz
  exact indicator_of_mem (show 0 < y.1 ∧ (y.1.toNNReal : WithTop ℝ≥0) ≤ τ ω from
    ⟨he.1, before_mono he.lt.le hω⟩) H

def atPoint (u : RF d Ω) (a : Point d) (ω : Ω) := u (a,ω)

theorem atPoint_meas (h : Measurable H) (a : Point d) : Measurable (atPoint H a) :=
  h.comp measurable_prodMk_left

def stoppedCost (P : Measure Ω) (τ : Clock Ω) (p : ℝ) (H : RF d Ω) (a : Point d) :=
  cost (P.restrict (before τ a.1)) p (atPoint H a)

def energy (P : Measure Ω) (τ : Clock Ω) (p : ℝ) (H : RF d Ω) :=
  ∫⁻ ω, cost (base d) p (fun y => Noise.stopAt τ H (y,ω)) ∂P

theorem energy_eq (hp : 0 < p) (hH : ξ.Predictable H) (hc : Causal a H)
    (hτ : IsStoppingTime ξ.F τ) :
    energy P τ p H = ∫⁻ y, stoppedCost P τ p H y ∂base d := by
  let _ := ξ.isProbability
  unfold energy cost
  have hm := (hH.stopAt hτ).measurable.eNorm.pow_const p
  rw [lintegral_lintegral_swap (f := fun ω y => ‖Noise.stopAt τ H (y,ω)‖ₑ ^ p)
    (hm.comp measurable_swap).aemeasurable]
  apply lintegral_congr
  intro y
  have he : (fun ω => Noise.stopAt τ H (y,ω)) = (before τ y.1).indicator (atPoint H y) := by
    funext ω
    by_cases hz : H (y,ω) = 0
    · exact (indicator_apply_eq_self.mpr fun _ => hz).trans
        (indicator_apply_eq_self.mpr fun _ => (show atPoint H y ω = 0 from hz)).symm
    · have hy := (hc y ω hz).1
      simp [Noise.stopAt,indicator, atPoint,before]
      split_ifs <;> grind
  exact (congrArg (cost P p) he).trans (cost_indicator hp (before_meas hτ _) _)

/-- Pathwise verification of the Lévy characteristic on a finite-volume set. -/
theorem char_finite_on (h : SmallJumps ξ p) {f : Point d → ℝ}
    (hf : Measurable f) (hs : ∀ y ∉ window D T, f y = 0)
    (he : cost (base d) p f ≠ ∞) :
    (∫⁻ y, ξ.characteristic (f y) ∂base d) ≠ ∞ := by
  let b := ‖driftCoeff ξ p 1‖ₑ
  let m := markMass ξ p 1
  let r := ξ.ν (large 1)
  let μ := (base d).restrict (window D T)
  have hμ : μ univ ≠ ∞ := by simpa [μ] using window_fin D T
  have hb : b ≠ ∞ := eNorm_ne_top
  have hm : m ≠ ∞ := markMass_fin h.pos h.finite _
  have hr : r ≠ ∞ := large_fin ξ le_rfl
  have he' : cost μ p f ≠ ∞ := ne_top_of_le_ne_top he (setLIntegral_le_lintegral _ _)
  have hfin : (∫⁻ y, b * (1 + ‖f y‖ₑ ^ p) +
      2 * (‖f y‖ₑ ^ p * m + r) ∂μ) ≠ ∞ := by
    rw [lintegral_add_left (by fun_prop) _,lintegral_const_mul' _ _ hb,
      lintegral_add_left measurable_const _,lintegral_const,
      lintegral_const_mul' _ _ (by finiteness),lintegral_add_right _ measurable_const,
      lintegral_const,lintegral_mul_const' _ _ hm]
    unfold cost at he'
    finiteness
  have hh : (window D T).indicator (fun y => ξ.characteristic (f y)) =
      fun y => ξ.characteristic (f y) := by
    ext y
    by_cases hy : y ∈ window D T
    · simp [hy]
    · simp [hy,hs y hy,ξ.characteristic_zero]
  rw [← hh,lintegral_indicator (window_meas _ _)]
  apply ne_top_of_le_ne_top hfin
  apply lintegral_mono
  intro y
  refine (char_bound h (le_refl 1) (f y)).trans (add_le_add ?_ le_rfl)
  by_cases hp : 1 ≤ p
  · apply mul_le_mul_right
    by_cases hy : ‖f y‖ₑ ≤ 1
    · exact hy.trans le_self_add
    · exact (show ‖f y‖ₑ ≤ ‖f y‖ₑ ^ p by
        simpa only [ENNReal.rpow_one] using
          ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hy) hp).trans le_add_self
  · simp [b,driftCoeff_zero h (not_le.mp hp)]

theorem admissible_of_energy_at (h : SmallJumps ξ p) (ht : a.1 ∈ Icc 0 T)
    (hH : ξ.Predictable H) (hc : Causal a H)
    (he : ∀ n : ℕ, 1 ≤ n → energy P (tau ξ D T n) p H ≠ ∞) :
    ξ.admissible H := by
  have hf : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      cost (base d) p (fun y => Noise.stopAt (tau ξ D T n) H (y,ω)) < ∞ := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 1 ≤ n
    · have hm := (hH.stopAt (tau_stopping ξ D T n)).measurable
      exact (ae_lt_top (hm.eNorm.pow_const p).lintegral_prod_left' (he n hn)).mono
        fun _ h _ => h
    · exact ae_of_all _ fun _ hh => (hn hh).elim
  filter_upwards [hf,tau_cover ξ D T a.1] with ω hω hcover
  obtain ⟨n,hn,hbefore⟩ := hcover
  have hk := (hω n hn).ne
  simp_rw [hc.on_event hbefore] at hk
  exact char_finite_on h (hH.measurable.comp measurable_prodMk_right) (hc.support (mem_singleton_cone ht) ω) hk

theorem admissible_of_energy (h : SmallJumps ξ p) (ha : a ∈ D.cone T)
    (hH : ξ.Predictable H) (hc : Causal a H)
    (he : ∀ n : ℕ, 1 ≤ n → energy P (tau ξ D T n) p H ≠ ∞) :
    ξ.admissible H := admissible_of_energy_at h ha.1 hH hc he

end WavePLC
