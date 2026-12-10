import PeriodicAcoustic.AntiperiodicProfile
import PeriodicAcoustic.Class540LiteralExamples
import PeriodicAcoustic.Class540PeriodicLower
import PeriodicAcoustic.Class540TrialPair

/-! The physical two-phase window of Class 540 under the literal material bounds. -/

noncomputable section

open Set MeasureTheory UnitAddTorus intervalIntegral

namespace PeriodicAcoustic.Class540

open TaperedTrial

attribute [local instance] circleHaarMeasureSpace

/-- The linear family in which each derivative vanishes at both short-cell joins. -/
def taperedAntiperiodicProfile {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) : AntiperiodicProfile (-(1/4)) where
  F := antiperiodicTrialValue ε δ z
  D := antiperiodicTrialSlope ε δ z
  continuousOn_F := (antiperiodicTrialValue_continuous hα hR z).continuousOn
  continuousOn_D := (antiperiodicTrialSlope_continuous hα z).continuousOn
  derivative t _ := (antiperiodicTrialValue_hasDerivAt hα hR z t).hasDerivWithinAt
  value_end := antiperiodicTrialValue_end hR z
  derivative_end := antiperiodicTrialSlope_end ε δ z

def taperedAntiperiodicTrials {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0 :=
  AntiperiodicProfile.linearChart (taperedAntiperiodicProfile hα hR)
    (fun z w t _ => antiperiodicTrialValue_add ε δ z w t)
    (fun c z t _ => antiperiodicTrialValue_smul ε δ c z t)

@[simp] theorem taperedAntiperiodicTrials_chart {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) :
    fibreChart (halfPeriodPhase 1) (taperedAntiperiodicTrials hα hR z) =
      (taperedAntiperiodicProfile hα hR z).formVector :=
  (taperedAntiperiodicProfile hα hR z).fibreChart_chartGraph

private theorem profile_mass_lower {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (ht : tail ε δ ≤ 1) (z : Fin 2 → ℂ) :
    (1/2)*massBound ε δ*(‖z 0‖^2+‖z 1‖^2) ≤
      ‖(taperedAntiperiodicProfile hα hR z).formVector.val‖^2 := by
  rw [AntiperiodicProfile.formVector_mass]
  change _ ≤ ∫ t in (-(1/4):ℝ)..(-(1/4)+1), ‖antiperiodicTrialValue ε δ z t‖^2
  rw [show -(1/4:ℝ)+1 = 3/4 by norm_num]
  exact antiperiodicTrial_mass_lower hα hR ht z

private theorem positive_massBound {ε δ : ℝ} (ht : tail ε δ < 1) :
    0 < massBound ε δ := by
  exact mul_pos (by norm_num [width]) (sq_pos_of_pos (sub_pos.mpr ht))

theorem taperedAntiperiodicTrials_injective {ε δ : ℝ} (hα : 0 < alpha ε δ)
    (hR : 0 < taperedResistance ε δ) (ht : tail ε δ < 1) :
    Function.Injective (taperedAntiperiodicTrials hα hR) := by
  let J := taperedAntiperiodicTrials hα hR
  have hker (z : Fin 2 → ℂ) (hz : J z = 0) : z = 0 := by
    have hm := profile_mass_lower hα hR ht.le z
    rw [← taperedAntiperiodicTrials_chart hα hR,show taperedAntiperiodicTrials hα hR z = 0 from hz,
      chart_value,map_zero,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hm
    have hp : 0 < (1/2)*massBound ε δ := mul_pos (by norm_num) (positive_massBound ht)
    have hz0 : ‖z 0‖^2 = 0 := by
      have hsum := nonpos_of_mul_nonpos_right hm hp
      nlinarith only [hsum,sq_nonneg ‖z 0‖,sq_nonneg ‖z 1‖]
    have hz1 : ‖z 1‖^2 = 0 := by
      have hsum := nonpos_of_mul_nonpos_right hm hp
      nlinarith only [hsum,sq_nonneg ‖z 0‖,sq_nonneg ‖z 1‖]
    funext j
    fin_cases j
    · change z 0 = 0
      exact norm_eq_zero.mp ((mul_eq_zero.mp (by simpa only [pow_two] using hz0)).elim id id)
    · change z 1 = 0
      exact norm_eq_zero.mp ((mul_eq_zero.mp (by simpa only [pow_two] using hz1)).elim id id)
  intro z w h
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,show J z = J w from h,sub_self]

/-- The given normalized-Haar axial average bounds the entire trial space
by the exact Class 540 antiperiodic threshold. -/
theorem antiperiodicUpper_of_material (A : Field) (hA : BoundedField A)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t))
    (hR : 0 < taperedResistance ε δ) (z : Fin 2 → ℂ) :
    let u := fibreChart (halfPeriodPhase 1)
      (taperedAntiperiodicTrials (add_pos_of_pos_of_nonneg hε hδ) hR z)
    (weakForm A u u).re ≤ antiperiodicUpper ε δ*‖u.val‖^2 := by
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  let p := taperedAntiperiodicProfile hα hR z
  have ht := tail_lt_one_of_parameters hε hεup hδ hδup
  have hn := positive_massBound ht
  have hm := profile_mass_lower hα hR ht.le z
  have hw : Continuous (fun t : ℝ => trialConductivity ε δ (2*t)) :=
    (trialConductivity_continuous ε δ).comp (continuous_const.mul continuous_id)
  have hcomp := p.formVector_weakForm_le A hA (fun t => trialConductivity ε δ (2*t))
    hw.continuousOn havg
  change _ ≤ ∫ t in (-(1/4):ℝ)..(-(1/4)+1),
    trialConductivity ε δ (2*t)*‖antiperiodicTrialSlope ε δ z t‖^2 at hcomp
  rw [show -(1/4:ℝ)+1 = 3/4 by norm_num] at hcomp
  let U := 8/(taperedResistance ε δ*massBound ε δ)
  have hU : 0 ≤ U := div_nonneg (by norm_num) (mul_nonneg hR.le hn.le)
  have hUp := (resistance_thresholds_separate hε hεup hδ hδup).1
  have hRN : 0 < trialResistance ε δ*trialNormBound ε δ := by
    rw [antiperiodicUpper_eq_resistance] at hUp
    exact ((div_pos_iff.mp hUp).resolve_right (by norm_num)).2
  have hUle : U ≤ antiperiodicUpper ε δ := by
    rw [antiperiodicUpper_eq_resistance]
    exact div_le_div_of_nonneg_left (by norm_num) hRN (resistance_mul_mass_ge hε hεup hδ hδup)
  let u := fibreChart (halfPeriodPhase 1) (taperedAntiperiodicTrials hα hR z)
  have hu : u = p.formVector := taperedAntiperiodicTrials_chart hα hR z
  change (weakForm A u u).re ≤ antiperiodicUpper ε δ*‖u.val‖^2
  rw [hu]
  calc
    _ ≤ (4/taperedResistance ε δ)*(‖z 0‖^2+‖z 1‖^2) :=
      hcomp.trans (antiperiodicTrial_energy_upper hα hR z)
    _ = U*((1/2)*massBound ε δ*(‖z 0‖^2+‖z 1‖^2)) := by
      unfold U
      field_simp [hR.ne',hn.ne']
      ring
    _ ≤ U*‖p.formVector.val‖^2 := mul_le_mul_of_nonneg_left hm hU
    _ ≤ antiperiodicUpper ε δ*‖p.formVector.val‖^2 :=
      mul_le_mul_of_nonneg_right hUle (sq_nonneg _)

/-- The two weak spectra are disjoint on the main Class 540 window under the
pointwise lower form bound and the transverse axial average bound. -/
theorem comparison_phases_disjoint_of_material (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t)) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) := by
  have hα : 0 < alpha ε δ := add_pos_of_pos_of_nonneg hε hδ
  have hR := resistance_pos hα ((loss_small hε hεup hδ hδup).trans (by norm_num))
  exact comparison_phases_disjoint_of_form_comparisons A hA hsym ha hell hε hεup hδ hδup
    (taperedAntiperiodicTrials hα hR) (physicalHalfCellObservations (halfPeriodPhase 1))
    (taperedAntiperiodicTrials_injective hα hR (tail_lt_one_of_parameters hε hεup hδ hδup))
    (periodicLower_of_material A hA hε hεup hδ hδup hcmp)
    (antiperiodicUpper_of_material A hA hε hεup hδ hδup havg hR)
    (cutComparison_of_material A hA (halfPeriodPhase 1) hε.le hδ hcmp)

/-- The main Class 540 no-flat window, also valid for bounded measurable
fields satisfying the same material inequalities. -/
theorem noFlatOn_of_material_comparisons (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ : ℝ} (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (havg : ∀ t ∈ Icc (-(1/4):ℝ) (-(1/4)+1),
      AntiperiodicProfile.transverseAxialAverage A (t : UnitAddCircle) ≤ trialConductivity ε δ (2*t)) :
    NoFlatOn A (Ico 0 (Real.pi^2/4)) := by
  intro E hE
  by_cases h : Present A 0 E
  · exact ⟨halfPeriodPhase 1,fun h' =>
      comparison_phases_disjoint_of_material A hA hsym ha hell hε hεup hδ hδup
        hcmp havg E hE ⟨h,h'⟩⟩
  · exact ⟨0,h⟩

/-- The lower material hypothesis supplies both periodic and cut estimates
throughout the resistance regime. Any physical trial space whose upper
threshold is strictly below that periodic floor then separates the two phases. -/
theorem comparison_phases_disjoint_of_material_and_trials (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    {ε δ U : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hcmp : RealElliptic (affineField A (lowerComparisonField ε δ) (-1)) 0)
    (hsep : U < min (periodicLower ε δ) (Real.pi^2/4))
    (J : (Fin 2 → ℂ) →ₗ[ℂ] formGraph 0) (hJ : Function.Injective J)
    (htrial : ∀ z : Fin 2 → ℂ, let u := fibreChart (halfPeriodPhase 1) (J z)
      (weakForm A u u).re ≤ U*‖u.val‖^2) :
    ∀ E ∈ Ico 0 (Real.pi^2/4), ¬ (Present A 0 E ∧ Present A (halfPeriodPhase 1) E) := by
  let g := min (periodicLower ε δ) (Real.pi^2/4)
  have hg : 0 ≤ g := by
    have h : 0 ≤ periodicLower ε δ := by
      change 0 ≤ 16 / (((Real.sqrt ε)⁻¹+(Real.sqrt (ε+δ))⁻¹) /
        Real.sqrt (1+2*ε+2*Real.sqrt (ε*(ε+δ))))
      positivity
    exact le_min h (by positivity)
  exact comparison_phases_disjoint_of_separated_thresholds A hA hsym ha hell hsep J
    (physicalHalfCellObservations (halfPeriodPhase 1)) hJ
    (periodicLower_of_material_of_gap A hA hε hδ hδ₁ hg le_rfl hcmp) htrial
    (cutComparison_of_material A hA (halfPeriodPhase 1) hε.le hδ hcmp)

/-- The Class 540 interval for the original rank-one mixed family. -/
theorem originalRankOneMixedField_noFlatOn {ε δ γ : ℝ}
    (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25) (hγ : 0 ≤ γ) (hγup : γ ≤ 1) :
    NoFlatOn (originalRankOneMixedField ε δ γ) (Ico 0 (Real.pi^2/4)) :=
  noFlatOn_of_material_comparisons _ (originalRankOneMixedField_bounded hε hδ hγ)
    (originalRankOneMixedField_symmetric ε δ γ) hε (originalRankOneMixedField_elliptic hδ)
    hε hεup hδ hδup (originalRankOneMixedField_lower hε.le)
    (fun t _ => originalRankOneMixedField_axialAverage_le hδ hγ hγup t)

/-- The Class 540 interval for the literal mixed field with unrestricted
finite bounds on its transverse data. -/
theorem literalMixedField_noFlatOn {ε δ : ℝ}
    (hε : 0 < ε) (hεup : ε ≤ 1/(10:ℝ)^12)
    (hδ : 0 ≤ δ) (hδup : δ ≤ 4*ε/25)
    {v : Cell → Fin 2 → ℝ} {G : Cell → Fin 2 → Fin 2 → ℝ} {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hvm : ∀ i, AEStronglyMeasurable (fun x => v x i) (volume : Measure Cell))
    (hvb : ∀ i, ∀ᵐ x ∂(volume : Measure Cell), |v x i| ≤ M)
    (hGm : ∀ i j, AEStronglyMeasurable (fun x => G x i j) (volume : Measure Cell))
    (hGb : ∀ i j, ∀ᵐ x ∂(volume : Measure Cell), |G x i j| ≤ N)
    (hGs : ∀ x i j, G x i j = G x j i)
    (hGp : ∀ x (z : Fin 2 → ℝ), 0 ≤ ∑ i, ∑ j, G x i j*(z i*z j)) :
    NoFlatOn (literalMixedField ε δ v G) (Ico 0 (Real.pi^2/4)) :=
  noFlatOn_of_material_comparisons _ (literalMixedField_bounded hε hδ hM hN hvm hvb hGm hGb)
    (literalMixedField_symmetric ε δ v G hGs) hε (literalMixedField_elliptic hδ v G hGp)
    hε hεup hδ hδup (literalMixedField_lower hε.le v G hGp)
    (fun t _ => literalMixedField_axialAverage_le hδ v G t)

end PeriodicAcoustic.Class540
