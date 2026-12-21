module

public import WavePLC.High.Interpolation
public import WavePLC.Cutoff.Noise
public import WavePLC.Restriction

@[expose] public section

/-!
# The truncated stochastic convolution, PLC Lemma 2.1

An observation at (t,x) only sees the cylinder (0,T] × closedBall x T.
All these cylinders have the same volume. Thus the constant can be chosen
before the domain D, the observation point and the predictable input H.
The integral is the Daniell integral for the basis with marks above n removed.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.Cutoff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : Noise d P} {p T : ℝ} {D : Domain d} {n : ℕ} {τ : Clock Ω}
  {a : Point d} {K : WaveKernel d} {H : RF d Ω}

theorem singleton_volume (x : Space d) (T : ℝ) :
    base d (window (Domain.singleton x) T) =
      base d (window (Domain.singleton 0) T) := by
  have hf (z : Space d) : (Domain.singleton z).footprint T = closedBall z T := by
    ext y
    simp [Domain.footprint,Domain.singleton,infDist_singleton,mem_closedBall]
  rw [window,window,hf,hf,base,Measure.prod_prod,Measure.prod_prod,
    Measure.addHaar_closedBall_center volume x T]

/-- The right hand side of the moment bound before multiplication by C.
The kernel already vanishes outside the strict past of a. -/
def convolutionCost (P : Measure Ω) (K : WaveKernel d) (D : Domain d) (T p : ℝ)
    (a : Point d) (H : RF d Ω) :=
  ∫⁻ y in D.cone T, (‖K.val a y‖ₑ ^ p + if 1 ≤ p then ‖K.val a y‖ₑ else 0) *
    cost P p (atPoint H y) ∂base d

theorem energy_le_convolutionCost (K : WaveKernel d) (D : Domain d) (T : ℝ)
    (a : Point d) (hp : 0 < p) (hH : ξ.Predictable H) (hτ : IsStoppingTime ξ.F τ) :
    energy P τ p (integrand K (onCone D T H) a) ≤ convolutionCost P K D T p a H := by
  have hG := integrand_pred K (onCone_pred D T hH) a
  rw [energy_eq hp hG (kernel_causal _ _ _) hτ,convolutionCost,
    ← lintegral_indicator (D.cone_closed T).measurableSet]
  apply lintegral_mono
  intro y
  change cost (P.restrict (before τ y.1)) p (fun ω => K.val a y * onCone D T H (y,ω)) ≤ _
  rw [cost_smul hp]
  by_cases hy : y ∈ D.cone T
  · rw [indicator_of_mem hy]
    simp_rw [onCone_eq hy]
    exact mul_le_mul' le_self_add (setLIntegral_le_lintegral _ _)
  · simp [onCone_zero hy,hy,cost,ENNReal.zero_rpow_of_pos hp]

/-- The cutoff convolution exists whenever the right hand side is finite.
The estimate holds for every representative of the stochastic integral. -/
def ConvolutionEstimate (ξ : Noise d P) (K : WaveKernel d) (T p : ℝ) (n : ℕ) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (D : Domain d) (a : Point d) (H : RF d Ω),
    a.1 ∈ Icc 0 T → ξ.Predictable H → convolutionCost P K D T p a H ≠ ∞ →
    (∃ I, (trim ξ n).Extension (integrand K (onCone D T H) a) I) ∧
      ∀ I, (trim ξ n).Extension (integrand K (onCone D T H) a) I →
        cost P p I ≤ C * convolutionCost P K D T p a H

private theorem convolution_of_volume {r : ℝ} (K : WaveKernel d)
    (hs : SmallJumps ξ r) (hrp : r ≤ p) (hn : 1 ≤ n)
    (hb : VolumeEstimate (trim ξ n) p T (Domain.singleton 0) n) :
    ConvolutionEstimate ξ K T p n := by
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨C,hC,?_⟩
  intro D a H ht hH hf
  let E := Domain.singleton a.2
  have hp := hs.pos.trans_le hrp
  have hL := (kernel_causal K (onCone D T H) a).localized (mem_singleton_cone ht)
  have hG := (trim_predictable ξ n _).mpr (integrand_pred K (onCone_pred D T hH) a)
  have ha : (trim ξ n).admissible (integrand K (onCone D T H) a) := by
    apply admissible_of_energy (D := E) (small_unchanged hs hn) (mem_singleton_cone ht)
      hG hL.causal
    intro j _
    exact High.lower_energy (trim ξ n) hL hs.pos hrp
      (ne_top_of_le_ne_top hf (energy_le_convolutionCost K D T a hp
        ((trim_predictable ξ n _).mpr hH) (tau_stopping _ _ _ _)))
  obtain ⟨I,hi⟩ := Noise.integral_exists hG ha
  refine ⟨⟨I,(Noise.extension_iff_integral hG).mpr hi⟩,fun J hJ => ?_⟩
  have hτ := tau_stopping (trim ξ n) E T n
  have h := (hb E (singleton_volume _ _) hL hτ le_rfl hG
    ((Noise.extension_iff_integral hG).mp hJ)).trans
      (mul_le_mul_right (energy_le_convolutionCost K D T a hp
        ((trim_predictable ξ n _).mpr hH) hτ) C)
  have hfull : before (tau (trim ξ n) E T n) a.1 = univ := by
    ext ω
    simp [before,tau_trim]
    exact le_top
  rwa [hfull,Measure.restrict_univ] at h

/-- PLC Lemma 2.1 on the line, for every finite real exponent p ≥ 2. -/
theorem convolution_one (Z : Noise 1 P) (T : ℝ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ConvolutionEstimate Z waveOne T p n :=
  convolution_of_volume waveOne (smallJumps_two Z) hp hn (High.volume_all _ _ _ hn hp)

/-- PLC Lemma 2.1 in the plane, with the small-jump and drift conditions. -/
theorem convolution_two {Z : Noise 2 P} (T : ℝ) (h : SmallJumps Z p)
    (_hp : p < 2) (hn : 1 ≤ n) : ConvolutionEstimate Z waveTwo T p n :=
  convolution_of_volume waveTwo h le_rfl hn (volumeEstimate (small_unchanged h hn) _ _ hn)

end WavePLC.Cutoff
