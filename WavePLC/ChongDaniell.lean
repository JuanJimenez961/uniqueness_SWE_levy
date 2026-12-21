module

public import WavePLC.Chong

@[expose] public section

/-!
# Chong's Lemma 6.2 for a homogeneous pure-jump Lévy basis

We now use the integrand K(a,y) H(y,ω) without cutting off its diagonal.
A Volterra kernel is zero for future inputs. Each deterministic time
slice is null for the control measure. This gives the same integral as
the strict-past version, with no assumption on K when the two times
coincide. On inadmissible sections we use +∞ as in Chong.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}

variable {K : Point d × Point d → ℝ} {H : RF d Ω} {a : Point d}

def NoFuture (K : Point d × Point d → ℝ) :=
  ∀ a y : Point d, a.1 < y.1 → K (a,y) = 0

def sectionInput (K : Point d × Point d → ℝ) (H : RF d Ω) (a : Point d) : RF d Ω :=
  fun z => K (a,z.1) * H z

theorem section_pred (hK : Measurable K) (hH : ξ.Predictable H) (a : Point d) :
    ξ.Predictable (sectionInput K H a) :=
  predictable_product (ξ.deterministic_predictable (hK.comp (measurable_prodMk_left (x := a)))) hH

theorem ae_positive_off (d : ℕ) (t : ℝ) :
    ∀ᵐ y ∂base d, 0 < y.1 ∧ y.1 ≠ t := by
  have h : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), 0 < s ∧ s ≠ t := by
    have he : ∀ᵐ s : ℝ ∂volume, s ≠ t := by simp [ae_iff]
    exact (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae he)
  exact Measure.quasiMeasurePreserving_fst.ae h

omit [MeasurableSpace Ω] in
theorem NoFuture.off_diagonal (h : NoFuture K) (H : RF d Ω) (a : Point d) :
    ∀ᵐ y ∂base d, ∀ ω, volterra K H a (y,ω) = sectionInput K H a (y,ω) := by
  filter_upwards [ae_positive_off d a.1] with y hy ω
  rcases lt_or_gt_of_ne hy.2 with ht | ht
  · simp [volterra,sectionInput,strictPast,hy.1,ht]
  · simp [volterra,sectionInput,h a y ht]

theorem NoFuture.admissible_iff (h : NoFuture K) (ξ : Noise d P)
    (H : RF d Ω) (a : Point d) :
    ξ.admissible (volterra K H a) ↔ ξ.admissible (sectionInput K H a) := by
  have he (ω : Ω) : (∫⁻ y, ξ.characteristic (volterra K H a (y,ω)) ∂base d) =
      ∫⁻ y, ξ.characteristic (sectionInput K H a (y,ω)) ∂base d := by
    apply lintegral_congr_ae
    filter_upwards [h.off_diagonal H a] with y hy using congrArg _ (hy ω)
  simp_rw [Noise.admissible,he]

/-- The deterministic set of sections admitting a Daniell integral. -/
def sectionDomain (ξ : Noise d P) (K : Point d × Point d → ℝ) (H : RF d Ω) :=
  {a | ∃ I, ξ.Extension (sectionInput K H a) I}

theorem sectionDomain_eq (hK : Measurable K) (hf : NoFuture K) (hH : ξ.Predictable H) :
    sectionDomain ξ K H = {a | ξ.admissible (volterra K H a)} := by
  ext a
  have h := section_pred hK hH a
  simp only [sectionDomain,mem_ofPred_eq,Noise.extension_iff_integral h,hf.admissible_iff]
  exact ⟨fun ⟨_,hi⟩ => hi.1,Noise.integral_exists h⟩

theorem sectionDomain_meas (hK : Measurable K) (hf : NoFuture K) (hH : ξ.Predictable H) :
    MeasurableSet (sectionDomain ξ K H) := by
  rw [sectionDomain_eq hK hf hH]
  exact admissible_points hK hH

/-- A predictable extended real field with values in (−∞, +∞]. -/
structure ExtendedPredictable (ξ : Noise d P) (X : Point d × Ω → EReal) : Prop where
  measurable : Measurable X
  predictable : Measurable[ξ.F.predictable.prod (borel (Space d))]
    (fun q : (ℝ≥0 × Ω) × Space d => X (((q.1.1 : ℝ), q.2), q.1.2))
  never_bot : ∀ z, X z ≠ ⊥

/-- Chong, Lemma 6.2, on the positive half-line with the Lévy basis
used here. H can in particular be σ ∘ φ for a predictable φ and Borel σ.
The identity is with *every* representative of the Daniell integral. -/
theorem chong_lemma_6_2 (hK : Measurable K) (hf : NoFuture K) (hH : ξ.Predictable H) :
    ∃ X : Point d × Ω → EReal, ExtendedPredictable ξ X ∧
      (∀ a I, ξ.Extension (sectionInput K H a) I → ∀ᵐ ω ∂P, X (a,ω) = (I ω : EReal)) ∧
      (∀ a, a ∉ sectionDomain ξ K H → ∀ ω, X (a,ω) = ⊤) := by
  classical
  let _ := ξ.isProbability
  obtain ⟨Y,hY,hi,_⟩ := chong_on_domain hK hH
  let X := fun z : Point d × Ω =>
    if z.1 ∈ sectionDomain ξ K H then (Y z : EReal) else ⊤
  have hs := ξ.predictableRegion_of_measurable (sectionDomain_meas hK hf hH)
  have hx : ExtendedPredictable ξ X := by
    refine ⟨Measurable.ite hs.measurable hY.measurable.coe_real_ereal measurable_const,
      Measurable.ite hs.predictable hY.predictable.coe_real_ereal measurable_const,?_⟩
    intro z
    unfold X
    split
    · exact EReal.coe_ne_bot _
    · exact top_ne_bot
  refine ⟨X,hx,?_,fun a ha ω => ite_eq_right ha⟩
  intro a I hI
  have ha : a ∈ sectionDomain ξ K H := ⟨I,hI⟩
  have hj := (Noise.extension_iff_integral (section_pred hK hH a)).mp hI
  have h := hi a ((hf.admissible_iff ξ H a).mpr hj.1)
  have he : volterra K H a =ᵐ[(base d).prod P] sectionInput K H a := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (hf.off_diagonal H a)]
      with z hz using hz z.2
  filter_upwards [h.congr_ae hj (volterra_pred hK hH a) (section_pred hK hH a) he] with ω hω
  simp only [X,ha,ite_true]
  exact congrArg Real.toEReal hω

end WavePLC
