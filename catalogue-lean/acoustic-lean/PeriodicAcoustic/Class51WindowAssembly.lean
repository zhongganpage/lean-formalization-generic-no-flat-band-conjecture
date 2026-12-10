import PeriodicAcoustic.Class51FirstTransverseForm
import PeriodicAcoustic.Class51TiltedZeroForm
import PeriodicAcoustic.Class51OneObservation
import PeriodicAcoustic.Class51OddTrial
import PeriodicAcoustic.Class51JointPenalty
import PeriodicAcoustic.Class51TiltedLabelProjection

/-! Assembly of the separated Class 51 lower comparison at the fixed
side phase. -/

noncomputable section

open MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

/-- The single physical observation on the joint symmetric ground pair. -/
def class51Observation : formGraph 0 →L[ℂ] ℂ :=
  (coefficientCLM (g 1 0 0) + coefficientCLM (g 1 (-1) 0) +
    coefficientCLM (g (-1) 0 (-1)) + coefficientCLM (g (-1) (-1) (-1))).comp (formGraphValue 0)

theorem class51Observation_apply (x : formGraph 0) :
    class51Observation x =
      mFourierCoeff (formGraphValue 0 x) (g 1 0 0) +
      mFourierCoeff (formGraphValue 0 x) (g 1 (-1) 0) +
      mFourierCoeff (formGraphValue 0 x) (g (-1) 0 (-1)) +
      mFourierCoeff (formGraphValue 0 x) (g (-1) (-1) (-1)) := by
  simp only [class51Observation,ContinuousLinearMap.comp_apply,add_apply,coefficientCLM_apply]

/-- Energy of the even sector of the separated comparison. -/
def evenComparisonEnergy (u : FormVector sidePhase) : ℝ :=
  tiltedReferenceForm u+‖u.grad 1‖^2

/-- Energy of an odd sector of the separated comparison, including its
first-transverse potential. -/
def oddComparisonEnergy (u : FormVector sidePhase) : ℝ :=
  tiltedReferenceForm u+‖u.grad 1‖^2+Real.pi^2*(∫ x, uniformOddPotential x*‖u.val x‖^2)

private theorem oddComparisonEnergy_nonneg (u : FormVector sidePhase) : 0 ≤ oddComparisonEnergy u := by
  have ht : 0 ≤ ∫ x, alpha2 x*‖u.grad 0 x‖^2 :=
    integral_nonneg (fun x => mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/50).trans (alpha2_floor x)) (sq_nonneg _))
  have hp : 0 ≤ ∫ x, uniformOddPotential x*‖u.val x‖^2 := by
    apply integral_nonneg
    intro x
    have hc := (Complex.re_le_norm (mFourier (g 0 1 0) x)).trans
      (((mFourier (g 0 1 0)).norm_coe_le_norm x).trans_eq mFourier_norm)
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hc)) (sq_nonneg _)
  unfold oddComparisonEnergy tiltedReferenceForm
  positivity

/-- The even sector stays above `5π²`. -/
theorem evenComparisonEnergy_lower (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, n 0 % 2 ≠ 0 → mFourierCoeff u.val n = 0) :
    (5*Real.pi^2)*‖u.val‖^2 ≤ evenComparisonEnergy u := by
  have hz := tiltedReference_lower_even u hm hSupp
  have hx := firstTransverse_free_lower sidePhase rfl u
  unfold evenComparisonEnergy
  linarith only [hz,hx]

/-- Every nonzero odd trial with zero tilted label excluded lies strictly
above the right endpoint of the Class 51 interval. -/
theorem oddComparisonEnergy_nonzeroLabel_strict (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val) (hu : u.val ≠ 0)
    (hSupp : ∀ n : Index, n 0 % 2 ≠ 1 ∨ tiltedLabel n = 0 → mFourierCoeff u.val n = 0) :
    ((19/4:ℝ)*Real.pi^2)*‖u.val‖^2 < oddComparisonEnergy u := by
  have hz := tiltedReference_lower_odd_nonzero u hm hSupp
  have hx := firstTransverse_uniformOdd_strict sidePhase rfl u hu
  unfold oddComparisonEnergy
  linarith only [hz,hx]

/-- In the zero tilted-label sector, a joint bound on the two ground-pair
penalties leaves the lower bound `247π²/50`. -/
theorem oddComparisonEnergy_zeroLabel_lower (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, tiltedLabel n ≠ 0 → mFourierCoeff u.val n = 0)
    (hPenalty : firstTransverseGroundPairMass u.val +
      (∑' m : ℤ, ‖oddZeroBondObservation u m‖^2) ≤ 2*‖u.val‖^2) :
    ((247/50:ℝ)*Real.pi^2)*‖u.val‖^2 ≤ oddComparisonEnergy u := by
  have hz := tiltedReference_lower_odd_zero_with_bond_penalty u hm hSupp
  have hx := firstTransverse_uniformOdd_lower_with_groundPenalty sidePhase rfl u
  have hxMass : 0 ≤ firstTransverseGroundPairMass u.val := by
    apply tsum_nonneg
    intro n
    unfold firstTransverseGroundPairTerm
    split <;> positivity
  have hScaled := mul_le_mul_of_nonneg_left hPenalty
    (show 0 ≤ (27/25:ℝ)*Real.pi^2 by positivity)
  have hCoeff := mul_le_mul_of_nonneg_right (show (47/60:ℝ) ≤ 27/25 by norm_num)
    (mul_nonneg (sq_nonneg Real.pi) hxMass)
  unfold oddComparisonEnergy
  linarith only [hz,hx,hScaled,hCoeff]

private def fourModeSum (f : CellL2) : ℂ :=
  mFourierCoeff f (g 1 0 0) + mFourierCoeff f (g 1 (-1) 0) +
    mFourierCoeff f (g (-1) 0 (-1)) + mFourierCoeff f (g (-1) (-1) (-1))

/-- The two physical penalties have their simultaneous mass bound as soon
as the four-mode observation is zero in the retained tilted sector. -/
theorem groundPairPenalty_le_of_fourModeSum (u : FormVector sidePhase)
    (hObs : mFourierCoeff u.val (g 1 0 0) + mFourierCoeff u.val (g 1 (-1) 0) +
      mFourierCoeff u.val (g (-1) 0 (-1)) + mFourierCoeff u.val (g (-1) (-1) (-1)) = 0) :
    firstTransverseGroundPairMass u.val + (∑' m : ℤ, ‖oddZeroBondObservation u m‖^2) ≤
      2*‖u.val‖^2 := by
  have h := jointCentralPairPenalty_le (mFourierCoeff u.val) (Transverse.sq_sum u.val).summable hObs
  rw [oddZeroBondObservation_tsum_eq_index]
  simpa only [firstTransverseGroundPairMass,firstTransverseGroundPairTerm,(Transverse.sq_sum u.val).tsum_eq]
    using h

private theorem strict_endpoint_of_three_sector_bounds
    (u e o₀ o₁ : FormVector sidePhase) (hu : u.val ≠ 0)
    (hMass : ‖u.val‖^2 = ‖e.val‖^2+‖o₀.val‖^2+‖o₁.val‖^2)
    (hE : (5*Real.pi^2)*‖e.val‖^2 ≤ evenComparisonEnergy e)
    (h₀ : ((247/50:ℝ)*Real.pi^2)*‖o₀.val‖^2 ≤ oddComparisonEnergy o₀)
    (h₁ : o₁.val ≠ 0 → ((19/4:ℝ)*Real.pi^2)*‖o₁.val‖^2 < oddComparisonEnergy o₁) :
    ((19/4:ℝ)*Real.pi^2)*‖u.val‖^2 <
      evenComparisonEnergy e+oddComparisonEnergy o₀+oddComparisonEnergy o₁ := by
  let L := (19/4:ℝ)*Real.pi^2
  have hEp : L < 5*Real.pi^2 :=
    mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have h₀p : L < (247/50:ℝ)*Real.pi^2 :=
    mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hEle : L*‖e.val‖^2 ≤ evenComparisonEnergy e :=
    (mul_le_mul_of_nonneg_right hEp.le (sq_nonneg _)).trans hE
  have h₀le : L*‖o₀.val‖^2 ≤ oddComparisonEnergy o₀ :=
    (mul_le_mul_of_nonneg_right h₀p.le (sq_nonneg _)).trans h₀
  have h₁le : L*‖o₁.val‖^2 ≤ oddComparisonEnergy o₁ := by
    by_cases h : o₁.val = 0
    · simpa only [h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using oddComparisonEnergy_nonneg o₁
    · exact (h₁ h).le
  change L*‖u.val‖^2 < _
  calc
    L*‖u.val‖^2 = L*‖e.val‖^2+L*‖o₀.val‖^2+L*‖o₁.val‖^2 := by rw [hMass]; ring
    _ < _ := by
      by_cases hz1 : o₁.val = 0
      · by_cases hz0 : o₀.val = 0
        · have he : e.val ≠ 0 := by
            intro h
            apply hu
            simpa [h,hz0,hz1] using hMass
          have hEstr := (mul_lt_mul_of_pos_right hEp (sq_pos_of_pos (norm_pos_iff.mpr he))).trans_le hE
          exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hEstr h₀le) h₁le
        · have h₀str := (mul_lt_mul_of_pos_right h₀p (sq_pos_of_pos (norm_pos_iff.mpr hz0))).trans_le h₀
          exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hEle h₀str) h₁le
      · exact add_lt_add_of_le_of_lt (add_le_add hEle h₀le) (h₁ hz1)

/-- At the fixed side phase, the physical form is strictly above the
right endpoint on the mean-zero kernel of the four-mode observation. -/
theorem strict_meanZero_sidePhase_gap_of_observation (x : formGraph 0)
    (hm : ZeroAxialMean (formGraphValue 0 x)) (hx : x ≠ 0)
    (hObs : class51Observation x = 0) :
    ((19/4 : ℝ)*Real.pi^2)*‖formGraphValue 0 x‖^2 <
      (weakForm tensor.field (fibreChart sidePhase x) (fibreChart sidePhase x)).re := by
  let u := fibreChart sidePhase x
  let e := axialParityFormVector 0 u
  let o := axialParityFormVector 1 u
  let o0 := tiltedZeroFormVector o
  let o1 := tiltedNonzeroFormVector o
  have hVal : u.val = formGraphValue 0 x := chart_value sidePhase x
  have hmU : ZeroAxialMean u.val := hVal.symm ▸ hm
  have hu : u.val ≠ 0 := by
    intro hz
    rw [hVal] at hz
    exact hx (formGraph_zero_of_value_zero 0 x hz)
  have hmParity (p : ℤ) : ZeroAxialMean (axialParityFormVector p u).val := by
    intro n hn
    simp [axialParityFormVector, axialParityL2_coeff, hmU n hn]
  have hParity (p : ℤ) (n : Index) (hn : n 0 % 2 ≠ p) :
      mFourierCoeff (axialParityFormVector p u).val n = 0 := by
    simp [axialParityFormVector, axialParityL2_coeff, hn]
  have hm0 : ZeroAxialMean o0.val := tiltedZeroFormVector_zeroAxialMean o (hmParity 1)
  have hm1 : ZeroAxialMean o1.val := tiltedNonzeroFormVector_zeroAxialMean o (hmParity 1)
  have hSupp0 (n : Index) (hn : tiltedLabel n ≠ 0) : mFourierCoeff o0.val n = 0 :=
    tiltedZeroFormVector_support o n (Or.inr hn)
  have hSupp1 (n : Index) (hn : n 0 % 2 ≠ 1 ∨ tiltedLabel n = 0) :
      mFourierCoeff o1.val n = 0 :=
    tiltedNonzeroFormVector_odd_support o (hParity 1) n hn
  have hFour : fourModeSum u.val = 0 := by
    rw [hVal]
    exact (class51Observation_apply x).symm.trans hObs
  have hKeep (n : Index) (ht : tiltedLabel n = 0) (hp : n 0 % 2 = 1) :
      mFourierCoeff o0.val n = mFourierCoeff u.val n := by
    change mFourierCoeff (tiltedZeroFormVector o).val n = _
    rw [tiltedZeroFormVector_value_coeff, ite_eq_left ht]
    change mFourierCoeff (axialParityL2 1 u.val) n = _
    rw [axialParityL2_coeff, ite_eq_left hp]
  have hFour0 : fourModeSum o0.val = 0 := by
    unfold fourModeSum at *
    rw [hKeep (g 1 0 0) (by decide) (by decide),
      hKeep (g 1 (-1) 0) (by decide) (by decide),
      hKeep (g (-1) 0 (-1)) (by decide) (by decide),
      hKeep (g (-1) (-1) (-1)) (by decide) (by decide)]
    exact hFour
  have hEven := evenComparisonEnergy_lower e (hmParity 0) (hParity 0)
  have hZero := oddComparisonEnergy_zeroLabel_lower o0 hm0 hSupp0
    (groundPairPenalty_le_of_fourModeSum o0 hFour0)
  have hNonzero (h : o1.val ≠ 0) :=
    oddComparisonEnergy_nonzeroLabel_strict o1 hm1 h hSupp1
  have hParMass : ‖u.val‖^2 = ‖e.val‖^2+‖o.val‖^2 := axialParityL2_norm_sq u.val
  have hLabMass : ‖o.val‖^2 = ‖o0.val‖^2+‖o1.val‖^2 := tiltedLabelFormVector_value_norm_sq o
  have hMass : ‖u.val‖^2 = ‖e.val‖^2+‖o0.val‖^2+‖o1.val‖^2 := by
    rw [hParMass, hLabMass, add_assoc]
  have hOddSplit : oddComparisonEnergy o0+oddComparisonEnergy o1 = oddComparisonEnergy o := by
    have hTilt : tiltedReferenceForm o0+tiltedReferenceForm o1 = tiltedReferenceForm o :=
      tiltedReferenceForm_label_split o (hmParity 1)
    have hGrad : ‖o.grad 1‖^2 = ‖o0.grad 1‖^2+‖o1.grad 1‖^2 :=
      tiltedLabelFormVector_grad_norm_sq o 1
    have hPot : (∫ t : Cell, uniformOddPotential t*‖o.val t‖^2) =
        (∫ t : Cell, uniformOddPotential t*‖o0.val t‖^2) +
        (∫ t : Cell, uniformOddPotential t*‖o1.val t‖^2) :=
      uniformOddPotential_label_split o
    unfold oddComparisonEnergy
    rw [← hTilt, hGrad, hPot]
    ring
  have hPhysical : evenComparisonEnergy e+oddComparisonEnergy o ≤ (weakForm tensor.field u u).re :=
    uniformSeparatedComparison_lower u hmU
  have hThree := strict_endpoint_of_three_sector_bounds u e o0 o1 hu hMass hEven hZero hNonzero
  rw [add_assoc, hOddSplit] at hThree
  rw [← hVal]
  exact hThree.trans_le hPhysical

/-- Every energy of the closed Class 51 window is absent at the fixed side phase. -/
theorem sidePhase_not_present_Class51_window :
    ∀ E ∈ Icc ((473/100 : ℝ)*Real.pi^2) ((19/4 : ℝ)*Real.pi^2),
      ¬ Present tensor.field sidePhase E :=
  sidePhase_not_present_Class51_of_trial_and_observation class51Observation.toLinearMap
    oddTrial oddTrial_zeroAxialMean oddTrial_energy_lt strict_meanZero_sidePhase_gap_of_observation

/-- The original Class 51 tensor has no flat energies in the claimed closed interval. -/
theorem noFlatOn_original_interval :
    NoFlatOn tensor.field (Icc ((473/100 : ℝ)*Real.pi^2) ((19/4 : ℝ)*Real.pi^2)) :=
  fun E hE => ⟨sidePhase, sidePhase_not_present_Class51_window E hE⟩

end PeriodicAcoustic.Class51
