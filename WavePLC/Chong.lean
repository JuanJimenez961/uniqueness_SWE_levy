module

public import WavePLC.Rectangles

@[expose] public section

/-!
# Predictable modification for Volterra integrals

This is the form of Chong's Lemma 6.2 used in Section 3. The noise is the
pure-jump noise of LevyIntegration. We work in positive time and integrate
over 0 < s < t. The kernel may be a signed, unbounded Borel function.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {H : RF d Ω}

private def boundedInput (H : RF d Ω) (n : ℕ) : RF d Ω :=
  (Prod.fst ⁻¹' spanningSets (base d) n).indicator (cut n ∘ H)

private theorem boundedInput_pred (hH : ξ.Predictable H) (n : ℕ) :
    ξ.Predictable (boundedInput H n) :=
  (ξ.predictableRegion_of_measurable (measurableSet_spanningSets _ n)).indicator
    (hH.comp (measurable_cut n))

private theorem boundedInput_adm (ξ : Noise d P) (H : RF d Ω) (n : ℕ) :
    ξ.admissible (boundedInput H n) := by
  have hs := ξ.simpleField_set (measurableSet_spanningSets (base d) n)
    (measure_spanningSets_lt_top _ n).ne
  obtain ⟨I,hI⟩ := ξ.simple_exists _ (hs.smul (n:ℝ))
  apply ξ.admissible_mono hI.1
  intro z
  by_cases hz : z.1 ∈ spanningSets (base d) n
  · simpa [boundedInput,hz] using cut_le n (H z)
  · simp [boundedInput,hz]

omit [MeasurableSpace Ω] in
private theorem boundedInput_eventually (H : RF d Ω) (z : Point d × Ω) :
    ∀ᶠ n : ℕ in atTop, boundedInput H n z = H z := by
  obtain ⟨N,hN⟩ := mem_iUnion.mp (show z.1 ∈ ⋃ n, spanningSets (base d) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  filter_upwards [eventually_ge_atTop N,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop |H z|)] with n hn h
  have hz := monotone_spanningSets (base d) hn hN
  simp [boundedInput,hz,cut,h]

omit [MeasurableSpace Ω] in
private theorem boundedInput_cases (H : RF d Ω) (a : Point d) (n : ℕ) (z : Point d × Ω) :
    strictPast (boundedInput H n) a z = 0 ∨
      strictPast (boundedInput H n) a z = strictPast H a z := by
  by_cases ht : 0 < z.1.1 ∧ z.1.1 < a.1
  · by_cases hz : z.1 ∈ spanningSets (base d) n
    · by_cases hm : |H z| ≤ n <;> simp [boundedInput,strictPast,ht,hz,cut,hm]
    · simp [boundedInput,strictPast,ht,hz]
  · simp [strictPast,ht]

/-- Integrand of a Volterra operator with predictable input H. -/
def volterra (K : Point d × Point d → ℝ) (H : RF d Ω) (a : Point d) : RF d Ω :=
  fun z => K (a,z.1) * strictPast H a z

theorem volterra_pred {K : Point d × Point d → ℝ} (hK : Measurable K)
    (hH : ξ.Predictable H) (a : Point d) : ξ.Predictable (volterra K H a) :=
  predictable_product (ξ.deterministic_predictable (hK.comp (measurable_prodMk_left (x := a))))
    (predictable_past hH a)

/-- Chong's predictable modification for admissible Volterra convolutions.
No integrability of H by itself, spatial regularity of K or joint choice of
the individual integrals is assumed. -/
theorem chong_predictable {K : Point d × Point d → ℝ} (hK : Measurable K)
    (hH : ξ.Predictable H) (ha : ∀ a, ξ.admissible (volterra K H a)) :
    HasVersion ξ (volterra K H) := by
  let L := SimpleFunc.approxOn K hK univ 0 (mem_univ _)
  let B := fun n => volterra (L n) (boundedInput H n)
  have hv : ∀ n, HasVersion ξ (B n) := fun n =>
    simple_version (boundedInput_pred hH n) (boundedInput_adm ξ H n) (L n)
  refine HasVersion.limit hv (volterra_pred hK hH) ha (fun a n z => ?_) (fun a z => ?_)
  · unfold B volterra
    rcases boundedInput_cases H a n z with h | h
    · rw [h,mul_zero,sub_zero]
    · rw [h,← sub_mul,abs_mul,abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hl := SimpleFunc.nnNorm_approxOn_le hK (mem_univ (0:ℝ)) (a,z.1) n
      rw [abs_sub_comm]
      simpa [L, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hl
  · have hl : Tendsto (fun n => L n (a,z.1)) atTop (𝓝 (K (a,z.1))) :=
      SimpleFunc.tendsto_approxOn hK (mem_univ _) (subset_closure (mem_univ _))
    refine (hl.mul (tendsto_const_nhds (x := strictPast H a z))).congr' ?_
    filter_upwards [boundedInput_eventually H z] with n hn
    by_cases ht : 0 < z.1.1 ∧ z.1.1 < a.1 <;> simp [B,volterra,strictPast,ht,hn]

/-- The set of output points where the integral exists is Borel. -/
theorem admissible_points {K : Point d × Point d → ℝ} (hK : Measurable K)
    (hH : ξ.Predictable H) :
    MeasurableSet {a | ξ.admissible (volterra K H a)} := by
  let _ := ξ.isProbability
  let W := fun q : (Point d × Ω) × Point d => volterra K H q.1.1 (q.2,q.1.2)
  have hW : Measurable W := by
    have ht : MeasurableSet {q : (Point d × Ω) × Point d | 0 < q.2.1 ∧ q.2.1 < q.1.1.1} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ)))
        (show Measurable fun q : (Point d × Ω) × Point d => q.2.1 from measurable_snd.fst)).inter
        (measurableSet_lt measurable_snd.fst measurable_fst.fst.fst)
    exact (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      ((hH.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).indicator ht)
  have hm : Measurable fun q : Point d × Ω =>
      ∫⁻ y, ξ.characteristic (volterra K H q.1 (y,q.2)) ∂base d :=
    (ξ.measurable_characteristic.comp hW).lintegral_prod_right'
  have he := measurable_measure_prodMk_left (ν := P) (measurableSet_eq_fun hm
    (measurable_const (a := (∞:ℝ≥0∞))))
  simp only [Noise.admissible,ae_iff,not_not]
  exact measurableSet_eq_fun he measurable_const

/-- A predictable version on all admissible sections, set to zero elsewhere. -/
theorem chong_on_domain {K : Point d × Point d → ℝ} (hK : Measurable K)
    (hH : ξ.Predictable H) :
    ∃ X : RF d Ω, ξ.Predictable X ∧
      (∀ a, ξ.admissible (volterra K H a) → ξ.IsIntegral (volterra K H a) (atPoint X a)) ∧
      (∀ a, ¬ξ.admissible (volterra K H a) → ∀ ω, X (a,ω) = 0) := by
  let S := {a | ξ.admissible (volterra K H a)}
  have hs : MeasurableSet S := admissible_points hK hH
  let L := (Prod.fst ⁻¹' S).indicator K
  have hl : Measurable L := hK.indicator (hs.preimage measurable_fst)
  have he (a : Point d) (ha : a ∈ S) : volterra L H a = volterra K H a := by
    ext z
    simp [volterra,L,ha]
  have hla (a : Point d) : ξ.admissible (volterra L H a) := by
    by_cases h : a ∈ S
    · rw [he a h]; exact h
    · rw [show volterra L H a = 0 by ext z; simp [volterra,L,h]]
      exact ξ.isIntegral_zero.1
  obtain ⟨X,hX,hi⟩ := (chong_predictable hl hH hla).version
  refine ⟨(Prod.fst ⁻¹' S).indicator X, (ξ.predictableRegion_of_measurable hs).indicator hX,
    fun a ha => ?_, fun a ha ω => indicator_of_notMem (show (a,ω) ∉ Prod.fst ⁻¹' S from ha) X⟩
  have he' : atPoint ((Prod.fst ⁻¹' S).indicator X) a = atPoint X a := by
    ext ω
    exact indicator_of_mem (show (a,ω) ∈ Prod.fst ⁻¹' S from ha) X
  rw [he', ← he a ha]
  exact hi a

end WavePLC
