import PeriodicAcoustic.Class56ReferenceCrossing
import PeriodicAcoustic.Class56CrossingShell
import PeriodicAcoustic.Class56DominantRowSigns

/-! Identify the actual bounded remainder with the corrected finite
axial bridge that has zero transverse mean. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43 Class49

attribute [local instance] circleHaarMeasureSpace

private def physicalAxialShift : ℂ := (Real.pi:ℂ)+(Real.pi:ℂ)*Complex.I

/-- The correction restores exactly the constant parts of axial lags ±1. -/
theorem alpha_sub_crossingProfile (x : Cell) :
    ((alpha x-crossingProfile x : ℝ) : ℂ) =
      (-3/40:ℂ)*(mFourier (g 1 0 0) x+mFourier (g (-1) 0 0) x) := by
  have h : alpha x-crossingProfile x = -(3/20:ℝ)*(fourier 1 (x 0)).re := by
    rw [alpha_eq_twoHarmonicProfile]
    norm_num [crossingProfile,Class48.twoHarmonicProfile,correctedFirstAxialHarmonic,
      Complex.mul_re,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im]
    ring
  have hChar (r : ℤ) : mFourier (g r 0 0) x = fourier r (x 0) := by
    simp [mFourier,Fin.prod_univ_three,g]
  rw [h,Complex.ofReal_mul,Complex.re_eq_add_conj,hChar,hChar,fourier_neg]
  push_cast
  ring

private theorem axialMultiplier_sub_corrected :
    axialProfileMultiplier alpha rawSign_alpha_continuous -
      axialProfileMultiplier crossingProfile crossingProfile_continuous =
        (-3/40:ℂ) • (characterL2Mul (g 1 0 0)+characterL2Mul (g (-1) 0 0)) := by
  apply ContinuousLinearMap.ext
  intro f
  let a := axialProfileMultiplier alpha rawSign_alpha_continuous f
  let b := axialProfileMultiplier crossingProfile crossingProfile_continuous f
  let U := characterL2Mul (g 1 0 0) f
  let V := characterL2Mul (g (-1) 0 0) f
  change a-b = (-3/40:ℂ) • (U+V)
  apply Lp.ext
  have ha : ∀ᵐ x ∂(volume : Measure Cell), a x = (alpha x:ℂ)*f x :=
    fieldEntryCLM_ae (fun x _ _ => alpha x)
      (continuous_boundedField (fun _ _ => rawSign_alpha_continuous)) 0 0 f
  have hb : ∀ᵐ x ∂(volume : Measure Cell), b x = (crossingProfile x:ℂ)*f x :=
    fieldEntryCLM_ae (fun x _ _ => crossingProfile x)
      (continuous_boundedField (fun _ _ => crossingProfile_continuous)) 0 0 f
  filter_upwards [Lp.coeFn_sub a b,Lp.coeFn_smul (-3/40:ℂ) (U+V),Lp.coeFn_add U V,
    characterL2Mul_ae (g 1 0 0) f,characterL2Mul_ae (g (-1) 0 0) f,ha,hb] with x hsub hsmul hadd hU hV hax hbx
  change U x = _ at hU
  change V x = _ at hV
  rw [hsub,Pi.sub_apply,hsmul,Pi.smul_apply,smul_eq_mul,hadd,Pi.add_apply,hU,hV,hax,hbx,← sub_mul,
    ← Complex.ofReal_sub,alpha_sub_crossingProfile]
  ring

private theorem normalizedHopMomentum_eq (r m : ℤ) :
    ((physicalScale:ℂ)⁻¹)*axialHopMomentum physicalAxialShift r m =
      shiftedAxialMomentum r*shiftedAxialMomentum m := by
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold physicalScale axialHopMomentum physicalAxialShift shiftedAxialMomentum
  push_cast
  field_simp [hp]
  ring

private theorem projectedAxialCharacter (r m j : ℤ) (f : CellL2) :
    axialL2Projection r (characterL2Mul (g j 0 0) (axialL2Projection m f)) =
      if r = m+j then characterL2Mul (g j 0 0) (axialL2Projection m f) else 0 := by
  rw [axialL2Projection_character_shift]
  change characterL2Mul (g j 0 0) (axialL2Projection (r-j) (axialL2Projection m f)) = _
  by_cases h : r = m+j
  · rw [ite_eq_left h,show r-j = m by omega,axialL2Projection_idempotent]
  · rw [ite_eq_right h,axialL2Projection_orthogonal (show r-j ≠ m by omega),map_zero]

/-- The exact correction on one ordered pair is its restored mean if
the pair is adjacent, and zero otherwise. -/
theorem normalizedReferenceHop_sub_corrected (r m : ℤ) :
    normalizedReferenceHop r m-((physicalScale:ℂ)⁻¹) •
      finiteAxialHop crossingProfile crossingProfile_continuous physicalAxialShift r m =
      if |r-m| = 1 then restoredMeanHop r m else 0 := by
  apply ContinuousLinearMap.ext
  intro f
  let p := axialL2Projection m f
  let A := axialProfileMultiplier alpha rawSign_alpha_continuous
  let B := axialProfileMultiplier crossingProfile crossingProfile_continuous
  let c := ((physicalScale:ℂ)⁻¹)*axialHopMomentum physicalAxialShift r m
  simp only [normalizedReferenceHop,finiteAxialHop,sub_apply,smul_apply,smul_smul,
    ContinuousLinearMap.comp_apply]
  change c • axialL2Projection r (A p)-c • axialL2Projection r (B p) = _
  rw [← smul_sub,← map_sub,← sub_apply,show A-B = _ from axialMultiplier_sub_corrected]
  simp only [smul_apply,add_apply,map_smul,map_add,p,projectedAxialCharacter]
  rw [show c = _ from normalizedHopMomentum_eq r m]
  by_cases hp : r=m+1
  · have hn : r ≠ m+(-1) := by omega
    have hl : r-m = 1 := by omega
    rw [ite_eq_left hp,ite_eq_right hn,add_zero,hl,ite_eq_left (by norm_num)]
    unfold restoredMeanHop
    simp only [hl,smul_apply,ContinuousLinearMap.comp_apply,smul_smul]
    congr 1
    ring
  · by_cases hn : r=m+(-1)
    · have hl : r-m = -1 := by omega
      rw [ite_eq_right hp,ite_eq_left hn,zero_add,hl,ite_eq_left (by norm_num)]
      unfold restoredMeanHop
      simp only [hl,smul_apply,ContinuousLinearMap.comp_apply,smul_smul]
      congr 1
      ring
    · have hl : ¬ |r-m| = 1 := by
        intro h
        by_cases hh : 0 ≤ r-m
        · rw [abs_of_nonneg hh] at h
          exact hp (by omega)
        · rw [abs_of_nonpos (le_of_not_ge hh)] at h
          exact hn (by omega)
      simp [hp,hn,hl]

/-- The source pairs are ordered from input row to output row. -/
def sourceCrossingPairs : Finset (ℤ × ℤ) :=
  (crossingReferenceRows.product crossingReferenceRows).filter
    fun e => sourceReferenceGroup e.2 ≠ sourceReferenceGroup e.1

theorem sourceCrossingPairs_offDiagonal : ∀ e ∈ sourceCrossingPairs, e.1 ≠ e.2 := by
  intro e he h
  exact (Finset.mem_filter.mp he).2 (congrArg sourceReferenceGroup h.symm)

private theorem restoredMeanLinks_eq_crossing_sum :
    (∑ r ∈ crossingReferenceRows, ∑ m ∈ crossingReferenceRows,
      if sourceReferenceGroup r ≠ sourceReferenceGroup m then
        if |r-m| = 1 then restoredMeanHop r m else 0
      else 0) = restoredMeanLinks := by
  have hRows : crossingReferenceRows = ({-3,-2,-1,0,1,2} : Finset ℤ) := by
    ext r
    simp only [crossingReferenceRows,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [hRows]
  norm_num [Finset.sum_insert,Finset.sum_singleton,Finset.mem_insert,Finset.mem_singleton,
    sourceReferenceGroup,restoredMeanLinks]
  abel

/-- The actual bounded crossing is exactly the normalized corrected
finite Fourier bridge. This identity transfers its exact shell
cancellation to the original Class 49 pencil. -/
theorem actualCrossing_eq_normalized_corrected_bridge :
    actualCrossing = ((physicalScale:ℂ)⁻¹) •
      finiteAxialBridge crossingProfile crossingProfile_continuous physicalAxialShift sourceCrossingPairs := by
  let H (r m : ℤ) := ((physicalScale:ℂ)⁻¹) •
      finiteAxialHop crossingProfile crossingProfile_continuous physicalAxialShift r m
  let A := ∑ r ∈ crossingReferenceRows, ∑ m ∈ crossingReferenceRows,
    if sourceReferenceGroup r ≠ sourceReferenceGroup m then H r m else 0
  have hTerm (r m : ℤ) :
      (if sourceReferenceGroup r ≠ sourceReferenceGroup m then normalizedReferenceHop r m else 0) =
      (if sourceReferenceGroup r ≠ sourceReferenceGroup m then H r m else 0)+
      (if sourceReferenceGroup r ≠ sourceReferenceGroup m then
        if |r-m| = 1 then restoredMeanHop r m else 0
      else 0) := by
    by_cases h : sourceReferenceGroup r ≠ sourceReferenceGroup m
    · simp only [ite_eq_left h]
      calc
        _ = (normalizedReferenceHop r m-H r m)+H r m := (sub_add_cancel _ _).symm
        _ = _ := by
          have hHop : normalizedReferenceHop r m-H r m = _ := normalizedReferenceHop_sub_corrected r m
          rw [hHop,add_comm]
    · simp [h]
  have hSum : uncorrectedCrossing = A+restoredMeanLinks := by
    unfold uncorrectedCrossing
    simp_rw [hTerm,Finset.sum_add_distrib]
    rw [restoredMeanLinks_eq_crossing_sum]
  have hScaled : A = ((physicalScale:ℂ)⁻¹) •
      finiteAxialBridge crossingProfile crossingProfile_continuous physicalAxialShift sourceCrossingPairs := by
    unfold finiteAxialBridge sourceCrossingPairs
    rw [Finset.sum_filter]
    change A = ((physicalScale:ℂ)⁻¹) • ∑ a ∈ crossingReferenceRows ×ˢ crossingReferenceRows,
      if sourceReferenceGroup a.2 ≠ sourceReferenceGroup a.1 then
        finiteAxialHop crossingProfile crossingProfile_continuous physicalAxialShift a.2 a.1 else 0
    rw [Finset.sum_product]
    simp_rw [Finset.smul_sum,smul_ite,smul_zero]
    exact Finset.sum_comm
  rw [actualCrossing,hSum,add_sub_cancel_right,hScaled]

/-- The actual normalized crossing vanishes after compression to a
phase whose shell avoids the five contact displacements. -/
theorem actualCrossing_shellCompression_eq_zero (e : ℝ) (β : TransversePhase)
    (hContacts : ∀ q ∈ contactShifts, ∀ m : TransverseIndex,
      m ∈ freeTransverseShell 1 1 e shellHalfWidth β →
        m+q ∉ freeTransverseShell 1 1 e shellHalfWidth β) :
    let χ := constantFiniteHopShellProjection 1 (physicalScale*e) (physicalScale*shellHalfWidth)
      (fun j => 2*Real.pi*β j) 0 crossingReferenceRows
    χ.comp (actualCrossing.comp χ) = 0 := by
  dsimp only
  rw [actualCrossing_eq_normalized_corrected_bridge,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]
  rw [crossingProfile_shellCompression_eq_zero e β hContacts physicalAxialShift
    crossingReferenceRows sourceCrossingPairs sourceCrossingPairs_offDiagonal,smul_zero]

end PeriodicAcoustic.Class56
