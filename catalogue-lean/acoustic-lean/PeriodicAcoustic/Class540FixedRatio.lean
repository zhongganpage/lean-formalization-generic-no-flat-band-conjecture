import PeriodicAcoustic.Class540GeneralTrial
import PeriodicAcoustic.Class540ResistanceAsymptotic
import PeriodicAcoustic.Class540TrialAsymptotic

/-! The exact harmonic resistance and the fixed-ratio limit in Class 540. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace PeriodicAcoustic.Class540

attribute [local instance] circleHaarMeasureSpace

/-- The ratio endpoint for the fixed-ratio comparison in Class 540. -/
def fixedRatioUpper : ℝ := (2*Real.sqrt upperCoefficient-1)⁻¹ ^ 2-1

theorem trialLimit_lt_harmonicLimit {r : ℝ} (hr : 0 ≤ r) (hratio : r < fixedRatioUpper) :
    8*Real.sqrt ((1+r)*upperCoefficient) < 4*(1+Real.sqrt (1+r)) := by
  let c := Real.sqrt upperCoefficient
  let s := Real.sqrt (1+r)
  have hC : 0 ≤ upperCoefficient := by norm_num [upperCoefficient]
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcSq : c^2 = upperCoefficient := Real.sq_sqrt hC
  have h₁ : (1/4:ℝ) < upperCoefficient := by norm_num [upperCoefficient]
  have hk : 0 < 2*c-1 := by nlinarith only [hc,hcSq,h₁]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s^2 = 1+r := Real.sq_sqrt (by linarith)
  have hsq : s^2 < (2*c-1)⁻¹ ^ 2 := by
    rw [hsSq]
    change r < (2*c-1)⁻¹ ^ 2-1 at hratio
    linarith only [hratio]
  have hlim : s < (2*c-1)⁻¹ := (sq_lt_sq₀ hs (inv_nonneg.mpr hk.le)).mp hsq
  have hprod : s*(2*c-1) < 1 := (lt_div_iff₀ hk).mp (by rwa [one_div])
  rw [Real.sqrt_mul (show 0 ≤ 1+r by linarith)]
  change 8*(s*c) < 4*(1+s)
  nlinarith only [hprod]

theorem harmonicLimit_lt_trialLimit {r : ℝ} (hr : 0 ≤ r) (hratio : fixedRatioUpper < r) :
    4*(1+Real.sqrt (1+r)) < 8*Real.sqrt ((1+r)*upperCoefficient) := by
  let c := Real.sqrt upperCoefficient
  let s := Real.sqrt (1+r)
  have hC : 0 ≤ upperCoefficient := by norm_num [upperCoefficient]
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcSq : c^2 = upperCoefficient := Real.sq_sqrt hC
  have h₁ : (1/4:ℝ) < upperCoefficient := by norm_num [upperCoefficient]
  have hk : 0 < 2*c-1 := by nlinarith only [hc,hcSq,h₁]
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsSq : s^2 = 1+r := Real.sq_sqrt (by linarith)
  have hsq : (2*c-1)⁻¹ ^ 2 < s^2 := by
    rw [hsSq]
    change (2*c-1)⁻¹ ^ 2-1 < r at hratio
    linarith only [hratio]
  have hlim : (2*c-1)⁻¹ < s := (sq_lt_sq₀ (inv_nonneg.mpr hk.le) hs).mp hsq
  have hprod : 1 < s*(2*c-1) := (div_lt_iff₀ hk).mp (by rwa [one_div])
  rw [Real.sqrt_mul (show 0 ≤ 1+r by linarith)]
  change 4*(1+s) < 8*(s*c)
  nlinarith only [hprod]

theorem harmonicOddLower_fixedRatio_scaled_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => (harmonicResistance ε (r*ε))⁻¹ / Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 (4*(1+Real.sqrt (1+r)))) := by
  have hn : 4*(1+Real.sqrt (1+r)) ≠ 0 := by positivity
  have h := (lowerAxial_harmonicResistance_scaled_limit hr).inv₀ (inv_ne_zero hn)
  simpa only [inv_inv,mul_inv_rev,div_eq_mul_inv] using h

theorem harmonicOddLower_fixedRatio_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => (harmonicResistance ε (r*ε))⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have h := (harmonicOddLower_fixedRatio_scaled_limit hr).mul hs
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (show 0 < ε from hε)).ne'

theorem harmonicPeriodicGap_fixedRatio_scaled_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε => harmonicPeriodicGap ε (r*ε) / Real.sqrt ε)
      (𝓝[>] (0:ℝ)) (𝓝 (4*(1+Real.sqrt (1+r)))) := by
  have hsmall := (harmonicOddLower_fixedRatio_limit hr).eventually
    (gt_mem_nhds (show 0 < Real.pi^2/4 by positivity))
  apply (harmonicOddLower_fixedRatio_scaled_limit hr).congr'
  filter_upwards [hsmall] with ε hε
  change (harmonicResistance ε (r*ε))⁻¹ / Real.sqrt ε =
    min (harmonicResistance ε (r*ε))⁻¹ (Real.pi^2/4) / Real.sqrt ε
  rw [min_eq_left hε.le]

/-- A harmonic periodic comparison with a strict upper trial threshold
gives disjointness of the two physical spectra below the cut. -/
theorem comparison_phases_disjoint_of_harmonic_trial (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t))
    (hη : 0 < η) (hη' : η < 1/2)
    (hTail : generalTrialTail η (trialResistance ε δ) < 1)
    (hSep : generalTrialUpper η (trialResistance ε δ) < harmonicPeriodicGap ε δ) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) := by
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  obtain ⟨U,hU,J,hJ,hJform⟩ :=
    exists_physicalTrial_of_strictThreshold A hA havg hα hη hη' hTail hSep
  exact comparison_phases_disjoint_of_separated_thresholds A hA hsym ha hell hU J
    (physicalHalfCellObservations (halfPeriodPhase 1)) hJ
    (periodicLower_of_material_harmonic A hA hε hδ hcmp) hJform
    (cutComparison_of_material A hA (halfPeriodPhase 1) hε.le hδ hcmp)

theorem fixedRatio_trial_separates_eventually {r : ℝ} (hr : 0 ≤ r) (hratio : r < fixedRatioUpper) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      generalTrialUpper (asymptoticTrialWidth ε) (trialResistance ε (r*ε)) <
        harmonicPeriodicGap ε (r*ε) := by
  have h := (generalTrialUpper_fixedRatio_scaled_limit hr).eventually_lt
    (harmonicPeriodicGap_fixedRatio_scaled_limit hr) (trialLimit_lt_harmonicLimit hr hratio)
  filter_upwards [self_mem_nhdsWithin,h] with ε hε he
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have he' := (div_lt_div_iff_of_pos_right hp).mp he
  exact he'

/-- Above the critical ratio, even the unpenalized trial threshold is
eventually larger than the harmonic lower bound. Consequently no admissible
choice of cutoff width satisfies this strict comparison there. -/
theorem fixedRatio_harmonic_trial_comparison_fails_eventually {r : ℝ}
    (hr : 0 ≤ r) (hratio : fixedRatioUpper < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ η : ℝ, 0 < η → η < 1/2 →
      generalTrialTail η (trialResistance ε (r*ε)) < 1 →
      harmonicPeriodicGap ε (r*ε) <
        generalTrialUpper η (trialResistance ε (r*ε)) := by
  have hu := (trialConductance_scaled_limit r).const_mul 8
  have h := (harmonicPeriodicGap_fixedRatio_scaled_limit hr).eventually_lt
    hu (harmonicLimit_lt_trialLimit hr hratio)
  filter_upwards [self_mem_nhdsWithin,h] with ε hε he
  intro η hη hη' hT
  have hp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hα : 0 < alpha ε (r*ε) := add_pos_of_pos_of_nonneg hε (mul_nonneg hr hε.le)
  have hcp : 0 < upperCoefficient := by norm_num [upperCoefficient]
  have hd : 0 < trialConductance ε (r*ε) :=
    Real.sqrt_pos.mpr (mul_pos hα (add_pos hcp hα))
  have hR : 0 < trialResistance ε (r*ε) := inv_pos.mpr hd
  have h₁ : harmonicPeriodicGap ε (r*ε) < 8/trialResistance ε (r*ε) := by
    apply (div_lt_div_iff_of_pos_right hp).mp
    change harmonicPeriodicGap ε (r*ε)/Real.sqrt ε <
      (8/(trialConductance ε (r*ε))⁻¹)/Real.sqrt ε
    simpa only [div_eq_mul_inv,inv_inv,mul_assoc] using he
  have hN := generalTrialNorm_pos hη' hT
  have hN₁ := generalTrialNorm_le_one hη hR hT
  apply h₁.trans_le
  unfold generalTrialUpper
  exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hR hN)
    (mul_le_of_le_one_right hR.le hN₁)

/-- The exact material inequalities exclude all flat energies below the cut
throughout the strict fixed-ratio range, for sufficiently small positive
minimum depth. The smallness threshold depends only on the ratio. -/
theorem noFlatOn_of_fixed_ratio {r : ℝ} (hr : 0 ≤ r) (hratio : r < fixedRatioUpper) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ (A : Field) (_ : BoundedField A),
      (∀ x i j, A x i j = A x j i) →
      (∀ {a : ℝ}, 0 < a → RealElliptic A a →
        RealElliptic (affineField A (lowerComparisonField ε (r*ε)) (-1)) 0 →
        (∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
          AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤
            trialConductivity ε (r*ε) (2*t)) →
        NoFlatOn A (Ico 0 (Real.pi^2/4))) := by
  let admissible (ε : ℝ) : Prop :=
    0 < ε ∧ 0 ≤ r*ε ∧ 0 < asymptoticTrialWidth ε ∧ asymptoticTrialWidth ε < 1/2 ∧
      generalTrialTail (asymptoticTrialWidth ε) (trialResistance ε (r*ε)) < 1 ∧
      generalTrialUpper (asymptoticTrialWidth ε) (trialResistance ε (r*ε)) <
        harmonicPeriodicGap ε (r*ε)
  have hev : {ε | admissible ε} ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [generalTrial_fixedRatio_eventually_admissible hr,
      fixedRatio_trial_separates_eventually hr hratio] with ε hT hS
    obtain ⟨hε,hδ,_,hη,hη',_,hTail⟩ := hT
    exact ⟨hε,hδ,hη,hη',hTail,hS⟩
  obtain ⟨ε₀,hε₀,hεset⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨ε₀,hε₀,fun ε hε A hA hsym a ha hell hcmp havg E hE => ?_⟩
  obtain ⟨hε',hδ,hη,hη',hTail,hSep⟩ := hεset hε
  by_cases hp : Present A 0 E
  · exact ⟨halfPeriodPhase 1, fun hanti =>
      comparison_phases_disjoint_of_harmonic_trial A hA hsym ha hell hε' hδ hcmp havg
        hη hη' hTail hSep E hE ⟨hp,hanti⟩⟩
  · exact ⟨0,hp⟩

end PeriodicAcoustic.Class540
