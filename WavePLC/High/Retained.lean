module

public import WavePLC.High.Dyadic

@[expose] public section

/-!
# The weight for a bounded space-time cylinder

Only the retained second mark moment enters the weight. On a finite
cylinder higher input moments control the second input moment.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {D : Domain d} {T : ℝ} {a : Point d} {n : ℕ} {H : RF d Ω} {τ : Clock Ω}

theorem lower_cost {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → ℝ)
    (hp : 0 < p) (hpq : p ≤ q) : cost μ p f ≤ μ univ + cost μ q f := by
  unfold cost
  rw [← one_mul (μ univ),← lintegral_const,← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro x
  rcases le_total ‖f x‖ₑ 1 with h|h
  · exact (ENNReal.rpow_le_one h hp.le).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hpq).trans le_add_self

theorem lower_energy (ξ : Noise d P) (ha : Localized D T a H)
    (hp : 0 < p) (hpq : p ≤ q) (he : energy P τ q H ≠ ∞) :
    energy P τ p H ≠ ∞ := by
  let _ := ξ.isProbability
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨window_fin D T,he⟩)
  have hu : (∫⁻ _ω : Ω, base d (window D T) ∂P) = base d (window D T) := by
    rw [lintegral_const,measure_univ,mul_one]
  unfold energy
  rw [← hu,← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro ω
  let f := fun y => Noise.stopAt τ H (y,ω)
  have h : (window D T).indicator f = f := by
    funext y
    exact indicator_apply_eq_self.mpr ((ha.stopped τ).support ω y)
  have hb := lower_cost ((base d).restrict (window D T)) f hp hpq
  rw [← cost_indicator hp (window_meas _ _),← cost_indicator (hp.trans_le hpq)
    (window_meas _ _),h,Measure.restrict_apply_univ] at hb
  exact hb

def amplitude (D : Domain d) (T : ℝ) (n : ℕ) (a : Mark d) :=
  (window D T).indicator (fun _ => ‖cut n a.2‖ₑ) a.1

theorem amplitude_meas (D : Domain d) (T : ℝ) (n : ℕ) : Measurable (amplitude D T n) :=
  ((measurable_cut n).comp measurable_snd).eNorm.indicator
    ((window_meas D T).preimage measurable_fst)

theorem amplitude_le (D : Domain d) (T : ℝ) (n : ℕ) (a : Mark d) :
    amplitude D T n a ≤ ‖cut n a.2‖ₑ := by
  by_cases h : a.1 ∈ window D T <;> simp [amplitude,h]

theorem amplitude_mass (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) :
    (∫⁻ z, amplitude D T n z ^ (2:ℝ) ∂ξ.intensity) =
      markMass ξ 2 n * base d (window D T) := by
  let _ := ξ.sigmaFinite
  have he (y : Point d) : (∫⁻ z, amplitude D T n (y,z) ^ (2:ℝ) ∂ξ.ν) =
      (window D T).indicator (fun _ => markMass ξ 2 n) y := by
    by_cases h : y ∈ window D T
    · simp [amplitude,h,markMass]
    · simp [amplitude,h]
  rw [Noise.intensity,lintegral_prod _ ((amplitude_meas D T n).pow_const (2:ℝ)).aemeasurable]
  simp_rw [he]
  rw [lintegral_indicator_const (window_meas _ _)]

def scale (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) : Scale ξ where
  ρ := amplitude D T n
  cap := n
  meas := amplitude_meas D T n
  bound := by
    intro z
    refine (amplitude_le _ _ _ _).trans ?_
    rw [Real.eNorm_eq_ofReal_abs,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
    exact ENNReal.ofReal_le_ofReal (cut_le _ _)
  finite := by
    rw [amplitude_mass]
    exact ENNReal.mul_ne_top (markMass_fin (by norm_num) (smallMoment_two ξ) _) (window_fin _ _)

theorem scale_mass (ξ : Noise d P) (D : Domain d) (T : ℝ) (n : ℕ) :
    (scale ξ D T n).μ univ = markMass ξ 2 n * base d (window D T) := by
  rw [Scale.μ,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact amplitude_mass ξ D T n

def lift (H : RF d Ω) : MarkField d Ω := fun ω z => H (z.1,ω)

theorem lift_meas (hH : Measurable H) : Measurable (Function.uncurry (lift H)) :=
  hH.comp (measurable_snd.fst.prodMk measurable_fst)

theorem major_retained (ξ : Noise d P) (ha : Localized D T a H) (n j : ℕ) :
    (scale ξ D T n).Major (retain (retained n H) j) (lift H) := by
  intro ω z
  refine (above_le _ _).trans ?_
  change ‖H (z.1,ω) * cut n z.2‖ₑ ≤ amplitude D T n z * ‖H (z.1,ω)‖ₑ
  by_cases hz : z.1 ∈ window D T
  · simp [amplitude,hz,eNorm_mul,mul_comm]
  · simp [ha.support ω z.1 hz]

omit [MeasurableSpace Ω] in
theorem retained_pos (ha : Localized D T a H) (n j : ℕ) (ω : Ω) (z : Mark d)
    (hz : clockTime z ≤ 0) : retain (retained n H) j ω z = 0 := by
  have he : H (z.1,ω) = 0 := by
    by_contra hn
    exact hz.not_gt (ha.causal z.1 ω hn).1
  simp [retain,retained,he,above]

theorem charge_bound (D : Domain d) (T : ℝ) (n : ℕ)
    (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) (p : ℝ) :
    (scale ξ D T n).charge p (lift (Noise.stopAt τ H)) ≤
      markMass ξ 2 n * energy P τ p H := by
  let _ := ξ.sigmaFinite
  have hfin := markMass_fin (by norm_num) (smallMoment_two ξ) n
  have h := (hH.stopAt hτ).measurable
  rw [energy,← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro ω
  let f := fun z : Mark d => ‖Noise.stopAt τ H (z.1,ω)‖ₑ ^ p
  have hm : Measurable f := ((h.comp (measurable_fst.prodMk measurable_const)).eNorm.pow_const p)
  change (∫⁻ z, f z ∂(scale ξ D T n).μ) ≤ markMass ξ 2 n * cost (base d) p _
  rw [Scale.μ,lintegral_withDensity_eq_lintegral_mul _
      ((scale ξ D T n).meas.pow_const (2:ℝ)) hm]
  let g := fun z : Mark d => ‖cut n z.2‖ₑ ^ (2:ℝ) * f z
  have hg : Measurable g :=
    (((measurable_cut n).comp measurable_snd).eNorm.pow_const (2:ℝ)).mul hm
  refine le_trans (b := ∫⁻ z, g z ∂ξ.intensity) (lintegral_mono fun z =>
    mul_le_mul_left (ENNReal.rpow_le_rpow (amplitude_le D T n z) (by norm_num)) _) ?_
  rw [Noise.intensity,lintegral_prod _ hg.aemeasurable,cost,← lintegral_const_mul' _ _ hfin]
  apply lintegral_mono
  intro y
  dsimp only [g,f]
  rw [lintegral_mul_const _ ((measurable_cut n).eNorm.pow_const (2:ℝ))]
  exact le_rfl

end WavePLC.High
