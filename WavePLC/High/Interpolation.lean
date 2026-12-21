module

public import WavePLC.High.Split

@[expose] public section

/-!
# The local moment bound for every real p ≥ 2

At each height t the stochastic integral splits into two integrals.
We use linearity and the bounds at 2 and q, and then integrate the
resulting deterministic estimate. No simultaneous choice of predictable
versions indexed by t is needed.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p q T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}
  {H : RF d Ω} {I : Ω → ℝ} {a : Point d} {t : ℝ}

private def upper (t x : ℝ) := if t < |x| then x else 0

private theorem upper_meas (t : ℝ) : Measurable (upper t) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    measurable_id measurable_const

private theorem upper_le (t x : ℝ) : |upper t x| ≤ |x| := by
  unfold upper
  split <;> simp

omit [MeasurableSpace Ω] in
private theorem upper_loc (ha : Localized D T a H) (t : ℝ) :
    Localized D T a (upper t ∘ H) ∧ Localized D T a (H - upper t ∘ H) := by
  have hc : Causal a (upper t ∘ H) :=
    fun y ω h => ha.causal y ω fun e => h (by simp [upper,e])
  exact ⟨⟨ha.time,hc,fun ω y h => by simp [upper,ha.support ω y h]⟩,
    ⟨ha.time,ha.causal.sub hc,fun ω y h => by simp [upper,ha.support ω y h]⟩⟩

omit [MeasurableSpace Ω] in
private theorem upper_stop (τ : Clock Ω) (H : RF d Ω) (t : ℝ) (z : Point d × Ω) :
    Noise.stopAt τ (upper t ∘ H) z = upper t (Noise.stopAt τ H z) := by
  simp only [Noise.stopAt,indicator,Function.comp_apply]
  split <;> simp [upper]

private def raw (τ : Clock Ω) (H : RF d Ω) (z : Ω × Point d) := Noise.stopAt τ H (z.2,z.1)

private theorem raw_meas (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) :
    Measurable (raw τ H) :=
  (hH.stopAt hτ).measurable.comp measurable_swap

private theorem raw_cost (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) (p : ℝ) :
    cost (P.prod (base d)) p (raw τ H) = energy P τ p H := by
  unfold cost
  rw [lintegral_prod _ ((raw_meas hH hτ).eNorm.pow_const p).aemeasurable]
  rfl

omit [MeasurableSpace Ω] in
private theorem test_raw (hq : 2 ≤ q) (ht : 0 < t) (p : ℝ) (τ : Clock Ω)
    (H : RF d Ω) (z : Ω × Point d) :
    test p q t (raw τ H z) =
      term p 2 t (raw τ (upper t ∘ H) z) + term p q t (raw τ (H - upper t ∘ H) z) := by
  have hq' : 0 < q := by linarith
  unfold raw
  rw [show Noise.stopAt τ (H - upper t ∘ H) =
    Noise.stopAt τ H - Noise.stopAt τ (upper t ∘ H) by
      simp only [Noise.stopAt,indicator_sub'], Pi.sub_apply, upper_stop]
  rcases lt_or_ge t |Noise.stopAt τ H (z.2,z.1)| with h|h
  · rw [test_large hq ht h.le]
    simp [upper,h,term,ENNReal.zero_rpow_of_pos hq']
  · rw [test_small hq ht h]
    simp [upper,not_lt.mpr h,term]

private theorem test_energy (hq : 2 ≤ q) (ht : 0 < t) (hH : ξ.Predictable H)
    (hτ : IsStoppingTime ξ.F τ) (p : ℝ) :
    (∫⁻ z, test p q t (raw τ H z) ∂P.prod (base d)) =
      ENNReal.ofReal (t^(p-2-1)) * energy P τ 2 (upper t ∘ H) +
      ENNReal.ofReal (t^(p-q-1)) * energy P τ q (H-upper t ∘ H) := by
  have hg := hH.comp (upper_meas t)
  have hm : Measurable (fun z => term p 2 t (raw τ (upper t ∘ H) z)) :=
    measurable_const.mul ((raw_meas hg hτ).eNorm.pow_const _)
  simp_rw [test_raw hq ht]
  rw [lintegral_add_left hm,term_cost,term_cost,raw_cost hg hτ,raw_cost (hH.sub hg) hτ]

private theorem test_output {μ : Measure Ω} {J : Ω → ℝ} (hq : 2 ≤ q)
    (hJ : AEMeasurable J μ) (I : Ω → ℝ) (p t : ℝ) :
    (∫⁻ ω, test p q t (I ω) ∂μ) ≤ 2 ^ q *
      (ENNReal.ofReal (t^(p-2-1)) * cost μ 2 J +
       ENNReal.ofReal (t^(p-q-1)) * cost μ q (I-J)) := by
  have hq' : 0 < q := by linarith
  have hm : AEMeasurable (fun ω => term p 2 t (J ω)) μ :=
    aemeasurable_const.mul (hJ.eNorm.pow_const _)
  refine (lintegral_mono (fun ω => test_le hq p t (I ω) (J ω))).trans ?_
  rw [lintegral_const_mul' _ _ (two_power_fin hq'),lintegral_add_left' hm,term_cost,
    ← term_cost μ p q t (I-J)]
  exact le_rfl

/-- The interpolation constant depends only on the two bounds and the powers. -/
theorem interpolate_bound (hp : 2 < p) (hq : p < q) {A B : ℝ≥0∞}
    (hA : A ≠ ∞) (hB : B ≠ ∞)
    (h₂ : MomentBound ξ 2 T D n A) (h₁ : MomentBound ξ q T D n B) :
    MomentBound ξ p T D n (2 ^ q * (A+B)) := by
  let _ := ξ.isProbability
  have hq' := hp.le.trans hq.le
  let C := 2 ^ q * (A+B)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (two_power_fin (by linarith))
    (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
  intro a τ H I ha hτ hle hH hi
  change _ ≤ C * energy P τ p H
  let μ := P.restrict (before τ a.1)
  let μ₀ := P.prod (base d)
  have ht (t : ℝ) (ht : 0 < t) :
      (∫⁻ ω, test p q t (I ω) ∂μ) ≤ C * ∫⁻ z, test p q t (raw τ H z) ∂μ₀ := by
    obtain ⟨hu,hv⟩ := upper_loc ha t
    have hg := hH.comp (upper_meas t)
    obtain ⟨J,hJ⟩ := Noise.integral_exists hg
      (ξ.admissible_mono hi.1 (fun z => upper_le t (H z)))
    have hIJ := ξ.linear hH hg hi hJ
    refine (test_output hq' (hJ.aemeasurable hg).restrict I p t).trans ?_
    unfold μ₀ C
    rw [test_energy hq' ht hH hτ, mul_assoc, mul_add (A+B)]
    apply mul_le_mul_right
    apply add_le_add
    · rw [mul_left_comm (A+B)]
      exact mul_le_mul_right ((h₂ hu hτ hle hg hJ).trans (mul_le_mul_left le_self_add _)) _
    · rw [mul_left_comm (A+B)]
      exact mul_le_mul_right ((h₁ hv hτ hle (hH.sub hg) hIJ).trans (mul_le_mul_left le_add_self _)) _
  apply (ENNReal.mul_le_mul_iff_right (splitFactor_pos hp q).ne' (splitFactor_fin p q)).mp
  rw [← test_cost hp hq (hi.aemeasurable hH).restrict,mul_left_comm (splitFactor p q) C,
    ← raw_cost hH hτ,← test_cost hp hq (raw_meas hH hτ).aemeasurable,← lintegral_const_mul' _ _ hC]
  exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono ht)

/-- Interpolation for the stopped stochastic integral. -/
theorem interpolate (hp : 2 < p) (hq : p < q)
    (h₂ : MomentEstimate ξ 2 T D n) (h₁ : MomentEstimate ξ q T D n) :
    MomentEstimate ξ p T D n := by
  obtain ⟨A,hA,h₂⟩ := h₂
  obtain ⟨B,hB,h₁⟩ := h₁
  exact ⟨_,ENNReal.mul_ne_top (two_power_fin (by linarith))
    (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),interpolate_bound hp hq hA hB h₂ h₁⟩

theorem volume_all (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) (hp : 2 ≤ p) :
    VolumeEstimate ξ p T D n := by
  rcases hp.eq_or_lt with he|hp
  · subst p
    exact volumeEstimate (smallJumps_two ξ) D T hn
  obtain ⟨k,hk⟩ := power_above (p+1)
  obtain ⟨A,hA,h₂⟩ := volumeEstimate (smallJumps_two ξ) D T hn
  obtain ⟨B,hB,h₁⟩ := volume_dyadic ξ D T hn k
  exact ⟨2 ^ power k * (A+B),ENNReal.mul_ne_top (two_power_fin (by linarith))
    (ENNReal.add_ne_top.mpr ⟨hA,hB⟩),fun E he =>
      interpolate_bound hp (by linarith) hA hB (h₂ E he) (h₁ E he)⟩

/-- The bound used for the line at any finite real p ≥ 2. -/
theorem moment_all (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) (hp : 2 ≤ p) :
    MomentEstimate ξ p T D n :=
  (volume_all ξ D T hn hp).local

theorem estimates_real (ξ : Noise 1 P) (T : ℝ) (hp : 2 ≤ p) :
    Estimates ξ waveOne T p := by
  have hp' : 0 < p := by linarith
  exact ⟨hp',waveOne_bound hp' T,fun D _ hn => moment_all ξ D T hn hp⟩

end WavePLC.High
