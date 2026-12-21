module

public import WavePLC.High.Retained
public import WavePLC.Existence

@[expose] public section

/-!
# Higher stopped moments for the original integral

The agreement theorem in LevyIntegration is used at exponent two to
identify the limit. The higher exponent is used in Fatou's inequality.
This separates integrability of the jumps from moment bounds up to a clock.
-/
open MeasureTheory ProbabilityTheory Filter Set Metric LevyIntegration
open scoped ENNReal NNReal Topology
noncomputable section
namespace WavePLC.High

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Noise d P}
  {W : Set (Mark d)} {R : MarkField d Ω} {p q : ℝ}

variable {D : Domain d} {T : ℝ} {a : Point d} {n : ℕ} {H : RF d Ω} {τ : Clock Ω}
  {I : Ω → ℝ} {C : ℝ≥0∞}

theorem centered_estimate (hp : 2 ≤ p) (hc : Bound (scale ξ D T n) p C)
    (hn : 1 ≤ n) (ha : Localized D T a H) (hτ : IsStoppingTime ξ.F τ)
    (hle : τ ≤ tau ξ D T n) (hH : ξ.Predictable H) (hi : ξ.IsIntegral H I)
    (he : energy P τ p H ≠ ∞) :
    cost (P.restrict (before τ a.1)) p (I - driftPart ξ p n (Noise.stopAt τ H)) ≤
      C * markMass ξ 2 n * energy P τ p H := by
  let _ := ξ.isProbability
  let G := Noise.stopAt τ H
  let R := retained n G
  have hG := hH.stopAt hτ
  have hr : ξ.RealPredictable R := retained_predictable hG n
  have h2 : (0:ℝ) < 2 := by norm_num
  have hm := markMass_fin h2 (smallMoment_two ξ) n
  have hf : (∫⁻ ω, ∫⁻ z, ‖R ω z‖ₑ ^ (2:ℝ) ∂ξ.intensity ∂P) ≠ ∞ := by
    rw [retained_cost h2 hH hm hτ]
    exact ENNReal.mul_ne_top hm (lower_energy ξ ha h2 hp he)
  have h1 : (1:ℝ) ≤ 2 := by norm_num
  have hs (j) := retain_first_finite h1 j hf
  have hb (j) : cost P p (ξ.centered (retain R j)) ≤ C * markMass ξ 2 n * energy P τ p H := by
    have hh := hc (hr.truncate j) (hs j) (retained_pos (ha.stopped τ) n j)
      (lift_meas hG.measurable) (major_retained ξ (ha.stopped τ) n j)
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_right (charge_bound D T n hH hτ p) _)
  have hE := before_meas hτ a.1
  obtain ⟨φ,hφ,hl⟩ := hi.2.exists_seq_tendsto_ae
  have ht := Noise.retained_limit h2 hH hi hr hE
    (retained_agrees ha hn hle) hf hφ.tendsto_atTop hl
  refine fatou_ae (u := fun j => ξ.centered (retain R (φ j)))
    (fun j => (ξ.centered_aemeasurable (hr.truncate _) (hs _)).restrict) ?_
    (fun j => (setLIntegral_le_lintegral _ _).trans (hb (φ j)))
  filter_upwards [ht,ae_restrict_mem hE] with ω hω heω
  have hd : driftPart ξ p n G ω = driftPart ξ 2 n G ω := by
    simp [driftPart,driftCoeff,shift,h1,h1.trans hp]
  change Tendsto _ _ (𝓝 (I ω - driftPart ξ p n G ω))
  rw [hd,← drift_on (smallJumps_two ξ) hn ha.causal heω]
  simpa only [Noise.retainedSum,h1,↓reduceIte] using hω

theorem volume_dyadic (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) (k : ℕ) :
    VolumeEstimate ξ (power k) T D n := by
  obtain ⟨C,hc,hb⟩ := uniform_dyadic (scale ξ D T n) k
  have hp := power_ge k
  have hp' : 0 < power k := lt_of_lt_of_le (by norm_num) hp
  have hm := markMass_fin (by norm_num) (smallMoment_two ξ) n
  let L := 2 ^ power k * (C * markMass ξ 2 n + driftFactor ξ D T (power k) n)
  have hf : L ≠ ∞ := ENNReal.mul_ne_top (two_power_fin hp') (ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top hc hm,driftFactor_fin ξ hp' D T n⟩)
  refine ⟨L+1,ENNReal.add_ne_top.mpr ⟨hf,ENNReal.one_ne_top⟩,?_⟩
  intro E hv a τ H I ha hτ hle hH hi
  have hmass : (scale ξ E T n).μ univ = (scale ξ D T n).μ univ := by
    rw [scale_mass,scale_mass,hv]
  by_cases he : energy P τ (power k) H = ∞
  · rw [he,ENNReal.mul_top (show L+1 ≠ 0 from (lt_of_lt_of_le zero_lt_one le_add_self).ne')]
    exact le_top
  refine le_trans (b := L * energy P τ (power k) H) ?_ (mul_le_mul_left le_self_add _)
  unfold L
  rw [← driftFactor_eq hv]
  exact combine_centered hp' (fun h => by linarith) ha hH hτ
    (centered_estimate hp (hb (scale ξ E T n) rfl hmass) hn ha hτ hle hH hi he)

theorem moment_dyadic (ξ : Noise d P) (D : Domain d) (T : ℝ) (hn : 1 ≤ n) (k : ℕ) :
    MomentEstimate ξ (power k) T D n :=
  (volume_dyadic ξ D T hn k).local

theorem estimates_one (ξ : Noise 1 P) (T : ℝ) (k : ℕ) :
    Estimates ξ waveOne T (power k) := by
  have hp : 0 < power k := lt_of_lt_of_le (by norm_num) (power_ge k)
  exact ⟨hp,waveOne_bound hp T,fun D _ hn => moment_dyadic ξ D T hn k⟩

theorem power_above (p : ℝ) : ∃ k : ℕ, p ≤ power k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt p (show (1:ℝ) < 2 by norm_num)
  exact ⟨k,hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩

end WavePLC.High
