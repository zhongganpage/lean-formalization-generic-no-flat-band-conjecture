import PeriodicAcoustic.Class39TransverseCoordinateMeasure
import PeriodicAcoustic.AxialOpticalChart

/-! A marked optical chart in the first transverse coordinate commutes
with axial and last-coordinate translations. Fixed Fourier moments in
the new coordinate are weighted Cartesian moments. -/

noncomputable section

open Filter MeasureTheory Topology UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class44

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalDisplacement_periodic (X : ℝ → ℝ) (hX : ∀ u, X (u+1) = X u+1) :
    Function.Periodic (fun u => X u-u) 1 := by
  intro u
  change X (u+1)-(u+1) = X u-u
  rw [hX]
  ring

private theorem opticalForward_periodic {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Function.Periodic (fun u => C.map u-u) 1 :=
  opticalDisplacement_periodic C.map (fun u => by simpa only [Int.cast_one] using C.forward_add_int u 1)

private theorem opticalInverse_periodic {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Function.Periodic (fun u => C.map.symm u-u) 1 :=
  opticalDisplacement_periodic C.map.symm (fun u => by simpa only [Int.cast_one] using C.inverse_add_int u 1)

/-- The marked forward circle map associated with the optical chart. -/
def firstOpticalForwardPoint {J : ℝ → ℝ} (C : AxialOpticalChart J) (u : UnitAddCircle) : UnitAddCircle :=
  u + ((opticalForward_periodic C).lift u : UnitAddCircle)

/-- The marked inverse circle map associated with the optical chart. -/
def firstOpticalInversePoint {J : ℝ → ℝ} (C : AxialOpticalChart J) (u : UnitAddCircle) : UnitAddCircle :=
  u + ((opticalInverse_periodic C).lift u : UnitAddCircle)

theorem firstOpticalForwardPoint_coe {J : ℝ → ℝ} (C : AxialOpticalChart J) (u : ℝ) :
    firstOpticalForwardPoint C (u : UnitAddCircle) = (C.map u : UnitAddCircle) := by
  rw [firstOpticalForwardPoint, Function.Periodic.lift_coe, ← AddCircle.coe_add]
  congr 1
  ring

theorem firstOpticalInversePoint_coe {J : ℝ → ℝ} (C : AxialOpticalChart J) (u : ℝ) :
    firstOpticalInversePoint C (u : UnitAddCircle) = (C.map.symm u : UnitAddCircle) := by
  rw [firstOpticalInversePoint, Function.Periodic.lift_coe, ← AddCircle.coe_add]
  congr 1
  ring

theorem firstOpticalInversePoint_forward {J : ℝ → ℝ} (C : AxialOpticalChart J) (u : UnitAddCircle) :
    firstOpticalInversePoint C (firstOpticalForwardPoint C u) = u := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective u
  simp only [firstOpticalForwardPoint_coe, firstOpticalInversePoint_coe, C.map.symm_apply_apply]

private theorem circleProjection_quotient :
    IsQuotientMap (fun u : ℝ => (u : UnitAddCircle)) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap

theorem firstOpticalForwardPoint_continuous {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Continuous (firstOpticalForwardPoint C) := by
  apply circleProjection_quotient.continuous_iff.mpr
  have hproj : Continuous (fun x : ℝ => (x : UnitAddCircle)) := AddCircle.continuous_mk' 1
  simpa only [Function.comp_def, firstOpticalForwardPoint_coe] using hproj.comp C.map.continuous

theorem firstOpticalInversePoint_continuous {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Continuous (firstOpticalInversePoint C) := by
  apply circleProjection_quotient.continuous_iff.mpr
  have hproj : Continuous (fun x : ℝ => (x : UnitAddCircle)) := AddCircle.continuous_mk' 1
  simpa only [Function.comp_def, firstOpticalInversePoint_coe] using hproj.comp C.map.symm.continuous

/-- The forward chart in the two transverse coordinates changes only the first. -/
def firstOpticalForwardDisplacement {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Fin 2 → TransverseCell → ℝ := fun i y => ![(opticalForward_periodic C).lift (y 0),0] i

/-- The inverse chart in the two transverse coordinates changes only the first. -/
def firstOpticalInverseDisplacement {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Fin 2 → TransverseCell → ℝ := fun i y => ![(opticalInverse_periodic C).lift (y 0),0] i

theorem firstOpticalForwardDisplacement_lift {J : ℝ → ℝ} (C : AxialOpticalChart J) (y : TransversePhase) :
    transverseDisplacementLift (firstOpticalForwardDisplacement C) y = ![C.map (y 0), y 1] := by
  funext i
  fin_cases i <;> simp [transverseDisplacementLift, firstOpticalForwardDisplacement,
    transverseTorusProjection, Function.Periodic.lift_coe]

theorem firstOpticalInverseDisplacement_lift {J : ℝ → ℝ} (C : AxialOpticalChart J) (y : TransversePhase) :
    transverseDisplacementLift (firstOpticalInverseDisplacement C) y = ![C.map.symm (y 0), y 1] := by
  funext i
  fin_cases i <;> simp [transverseDisplacementLift, firstOpticalInverseDisplacement,
    transverseTorusProjection, Function.Periodic.lift_coe]

theorem firstOpticalForwardDisplacement_smooth {J : ℝ → ℝ} (C : AxialOpticalChart J) (i : Fin 2) :
    ContDiff ℝ ∞ (firstOpticalForwardDisplacement C i ∘ transverseTorusProjection) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : TransversePhase =>
      (opticalForward_periodic C).lift ((y 0 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact (C.forward_smooth.sub contDiff_id).comp (contDiff_apply ℝ ℝ (0 : Fin 2))
  · exact contDiff_const

theorem firstOpticalInverseDisplacement_smooth {J : ℝ → ℝ} (C : AxialOpticalChart J) (i : Fin 2) :
    ContDiff ℝ ∞ (firstOpticalInverseDisplacement C i ∘ transverseTorusProjection) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun y : TransversePhase =>
      (opticalInverse_periodic C).lift ((y 0 : ℝ) : UnitAddCircle))
    simp only [Function.Periodic.lift_coe]
    exact (C.inverse_smooth.sub contDiff_id).comp (contDiff_apply ℝ ℝ (0 : Fin 2))
  · exact contDiff_const

theorem firstOpticalDisplacement_leftInverse {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Function.LeftInverse (transverseDisplacementLift (firstOpticalInverseDisplacement C))
      (transverseDisplacementLift (firstOpticalForwardDisplacement C)) := by
  intro y
  rw [firstOpticalInverseDisplacement_lift, firstOpticalForwardDisplacement_lift]
  funext i
  fin_cases i <;> simp

theorem firstOpticalDisplacement_rightInverse {J : ℝ → ℝ} (C : AxialOpticalChart J) :
    Function.RightInverse (transverseDisplacementLift (firstOpticalInverseDisplacement C))
      (transverseDisplacementLift (firstOpticalForwardDisplacement C)) := by
  intro y
  rw [firstOpticalForwardDisplacement_lift, firstOpticalInverseDisplacement_lift]
  funext i
  fin_cases i <;> simp

theorem firstOpticalForwardDisplacement_matrix {J : ℝ → ℝ} (C : AxialOpticalChart J) (y : TransversePhase) :
    transverseDisplacementMatrix (firstOpticalForwardDisplacement C) (transverseTorusProjection y) =
      !![J (y 0), 0; 0, 1] := by
  have he : (fun t : ℝ => (opticalForward_periodic C).lift
      (transverseTorusProjection y 0 + (t : UnitAddCircle))) =
      fun t => C.map (y 0+t) - (y 0+t) := by
    funext t
    simp only [transverseTorusProjection, ← AddCircle.coe_add, Function.Periodic.lift_coe]
  have hd : HasDerivAt (fun t : ℝ => C.map (y 0+t)-(y 0+t)) (J (y 0)-1) 0 :=
    (HasDerivAt.comp_const_add (y 0) 0 (by simpa only [add_zero] using C.deriv (y 0))).sub
      ((hasDerivAt_id (0 : ℝ)).const_add (y 0))
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transverseDisplacementMatrix, firstOpticalForwardDisplacement, he, hd.deriv]

theorem firstOpticalDet_eq {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hpos : ∀ t, 0 < J t) (y : TransverseCell) :
    |Matrix.det (transverseDisplacementMatrix (firstOpticalForwardDisplacement C) y)| =
      hJ.lift (y 0) := by
  have hy (i : Fin 2) : ∃ z : ℝ, (z : UnitAddCircle) = y i :=
    QuotientAddGroup.mk_surjective (y i)
  choose z hz using hy
  have he : transverseTorusProjection z = y := funext hz
  rw [← he, firstOpticalForwardDisplacement_matrix, Matrix.det_fin_two_of]
  simp [transverseTorusProjection, Function.Periodic.lift_coe, abs_of_pos (hpos (z 0))]

private theorem integral_firstEval (g : UnitAddCircle → ℂ) (hg : Continuous g) :
    (∫ y : TransverseCell, g (y 0)) = ∫ x : UnitAddCircle, g x := by
  let p (y : TransverseCell) := y 0
  have hp : MeasurePreserving p (volume : Measure TransverseCell) (volume : Measure UnitAddCircle) := by
    simpa only [volume_pi] using
      (measurePreserving_eval (μ := fun _ : Fin 2 => (volume : Measure UnitAddCircle)) 0)
  have hMap : AEStronglyMeasurable g (Measure.map p (volume : Measure TransverseCell)) := by
    rw [hp.map_eq]
    exact hg.aestronglyMeasurable
  change (∫ y : TransverseCell, g (p y)) = ∫ x : UnitAddCircle, g x
  rw [← integral_map hp.measurable.aemeasurable hMap, hp.map_eq]

/-- Exact one-coordinate substitution for the same normalized Haar
measure used for the cyclic Fourier coefficient. -/
theorem integral_comp_firstOpticalInversePoint {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hpos : ∀ t, 0 < J t)
    (g : UnitAddCircle → ℂ) (hg : Continuous g) (hJc : Continuous J) :
    (∫ X : UnitAddCircle, g (firstOpticalInversePoint C X)) =
      ∫ x : UnitAddCircle, (hJ.lift x : ℂ)*g x := by
  have hJlift : Continuous hJ.lift := circleProjection_quotient.continuous_iff.mpr (by
    simpa only [Function.comp_def, Function.Periodic.lift_coe] using hJc)
  calc
    _ = ∫ y : TransverseCell, g (firstOpticalInversePoint C (y 0)) :=
      (integral_firstEval _ (hg.comp (firstOpticalInversePoint_continuous C))).symm
    _ = ∫ y : TransverseCell, ((|Matrix.det (transverseDisplacementMatrix
        (firstOpticalForwardDisplacement C) y)| : ℝ) : ℂ)*g (y 0) :=
      integral_comp_inverse_transverseDisplacementMap
        _ _ (firstOpticalForwardDisplacement_smooth C) (firstOpticalInverseDisplacement_smooth C)
        (firstOpticalDisplacement_leftInverse C) (firstOpticalDisplacement_rightInverse C)
        (fun y => g (y 0)) (hg.comp (continuous_apply 0))
    _ = ∫ x : UnitAddCircle, (hJ.lift x : ℂ)*g x := by
      simp_rw [firstOpticalDet_eq C hJ hpos]
      exact integral_firstEval _ ((Complex.continuous_ofReal.comp hJlift).mul hg)

/-- The multiplier in the original Cartesian integral for a fixed new-coordinate harmonic. -/
def firstOpticalWeight {J : ℝ → ℝ} (C : AxialOpticalChart J) (hJ : Function.Periodic J 1)
    (h : ℤ) (x : UnitAddCircle) : ℂ :=
  (hJ.lift x : ℂ) * fourier (-h) (firstOpticalForwardPoint C x)

theorem firstOpticalWeight_continuous {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hJc : Continuous J) (h : ℤ) :
    Continuous (firstOpticalWeight C hJ h) := by
  have hLift : Continuous hJ.lift := circleProjection_quotient.continuous_iff.mpr (by
    simpa only [Function.comp_def, Function.Periodic.lift_coe] using hJc)
  exact (Complex.continuous_ofReal.comp hLift).mul
    ((fourier _).continuous.comp (firstOpticalForwardPoint_continuous C))

/-- The first-coordinate Fourier moment in optical coordinates is exactly
a weighted Cartesian moment at the same axial and last coordinates. -/
theorem firstOpticalFourierMoment_eq {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (hJ : Function.Periodic J 1) (hJc : Continuous J) (hpos : ∀ t, 0 < J t)
    (ρ : Cell → ℝ) (hρ : Continuous ρ) (t z : UnitAddCircle) (h : ℤ) :
    (∫ X : UnitAddCircle, fourier (-h) X * (ρ ![t, firstOpticalInversePoint C X, z] : ℂ)) =
      ∫ x : UnitAddCircle, firstOpticalWeight C hJ h x * (ρ ![t,x,z] : ℂ) := by
  let g (x : UnitAddCircle) := fourier (-h) (firstOpticalForwardPoint C x) * (ρ ![t,x,z] : ℂ)
  have hvec : Continuous (fun x : UnitAddCircle => (![t,x,z] : Cell)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
  have hg : Continuous g := ((fourier (-h)).continuous.comp
    (firstOpticalForwardPoint_continuous C)).mul (Complex.continuous_ofReal.comp (hρ.comp hvec))
  have hback (x : UnitAddCircle) : firstOpticalForwardPoint C (firstOpticalInversePoint C x) = x := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [firstOpticalInversePoint_coe, firstOpticalForwardPoint_coe, C.map.apply_symm_apply]
  simpa only [g, firstOpticalWeight, hback, mul_assoc] using
    integral_comp_firstOpticalInversePoint C hJ hpos g hg hJc

/-- Pull a profile into the optical chart without any density factor. -/
def firstOpticalTransport {J : ℝ → ℝ} (C : AxialOpticalChart J) (f : Cell → ℝ) (x : Cell) : ℝ :=
  f ![x 0, firstOpticalInversePoint C (x 1), x 2]

theorem firstOpticalTransport_eq_productPullback {J : ℝ → ℝ} (C : AxialOpticalChart J) (f : Cell → ℝ) :
    firstOpticalTransport C f = transverseTransportedAxialProfile (firstOpticalInverseDisplacement C) f := by
  funext x
  unfold firstOpticalTransport transverseTransportedAxialProfile
  apply congrArg f
  funext i
  fin_cases i
  · change x 0 = x 0 + ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_zero, add_zero]
  · rfl
  · change x 2 = x 2 + ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_zero, add_zero]

theorem realCoordinateDeriv_firstOpticalTransport {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (f : Cell → ℝ) (j : Fin 3) (hj : j ≠ 1) :
    realCoordinateDeriv j (firstOpticalTransport C f) =
      firstOpticalTransport C (realCoordinateDeriv j f) := by
  funext x
  unfold realCoordinateDeriv firstOpticalTransport
  congr 1
  funext t
  apply congrArg f
  funext i
  fin_cases i <;> simp [coordinateShift, Pi.single_eq_of_ne (Ne.symm hj)]

/-- All derivative orders in the two untouched directions commute with
the chart, so the original mixed derivative budgets suffice. -/
theorem realCoordinateDeriv_iterate_firstOpticalTransport {J : ℝ → ℝ} (C : AxialOpticalChart J)
    (f : Cell → ℝ) (j : Fin 3) (hj : j ≠ 1) (k : ℕ) :
    (realCoordinateDeriv j)^[k] (firstOpticalTransport C f) =
      firstOpticalTransport C ((realCoordinateDeriv j)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      realCoordinateDeriv_firstOpticalTransport C _ j hj]

end PeriodicAcoustic.Class44

