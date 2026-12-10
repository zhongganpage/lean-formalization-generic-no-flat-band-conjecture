import PeriodicAcoustic.Class41LayeredAxialOptical
import PeriodicAcoustic.Class39RepetitionProfile

/-! The fixed axial change of variables and its scalar correction
preserve zero average in the independent fast variable. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic.Class41

open Class39

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- One axial derivative commutes with taking the average of the fast
variable. The derivative budget is shared by all slices. -/
theorem realCoordinateDeriv_zero_fastMean
    (β : UnitAddCircle → Cell → ℝ)
    (hβ : ∀ u, SmoothPeriodicScalar (fun x => (β u x : ℂ)))
    (hCont : ∀ x, Continuous (fun u => β u x))
    (hDCont : ∀ x, Continuous (fun u => realCoordinateDeriv 0 (β u) x))
    {B : ℝ} (hB : ∀ u x, |realCoordinateDeriv 0 (β u) x| ≤ B)
    (hMean : ∀ x, (∫ u : UnitAddCircle, β u x) = 0) (x : Cell) :
    (∫ u : UnitAddCircle, realCoordinateDeriv 0 (β u) x) = 0 := by
  let F (t : ℝ) (u : UnitAddCircle) := β u (x+coordinateShift 0 t)
  let D (t : ℝ) (u : UnitAddCircle) := realCoordinateDeriv 0 (β u) (x+coordinateShift 0 t)
  have hF (t : ℝ) : Continuous (F t) := hCont _
  have hdf (u : UnitAddCircle) (t : ℝ) : HasDerivAt (fun t => F t u) (D t u) t := by
    have h := (hβ u).hasDerivAt_translate x 0 t
    rw [coordinateDeriv_ofReal _ (hβ u) 0] at h
    simpa only [F,D,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure UnitAddCircle)) (F := F) (F' := D)
    (x₀ := (0:ℝ)) (s := univ) univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hDCont _).aestronglyMeasurable)
    (Eventually.of_forall fun u t _ => by simpa only [D,Real.norm_eq_abs] using hB u (x+coordinateShift 0 t))
    (integrable_const B) (Eventually.of_forall fun u t _ => hdf u t)).2
  have hzero : (fun t : ℝ => ∫ u : UnitAddCircle, F t u) = 0 := funext fun t => hMean _
  rw [hzero] at h
  have he := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  simpa only [D,coordinateShift_zero,add_zero] using he

theorem axialOpticalTransportedProfile_preserves_fastMean
    (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (β : UnitAddCircle → Cell → ℝ)
    (hMean : ∀ x, (∫ u : UnitAddCircle, β u x) = 0) (x : Cell) :
    (∫ u : UnitAddCircle, axialOpticalTransportedProfile ψ J (β u) x) = 0 := by
  simp only [axialOpticalTransportedProfile,integral_const_mul,hMean,mul_zero]

/-- The scalar correction has the same zero fast mean as the principal
perturbation once the axial derivative is averaged as well. -/
theorem axialDensityCorrection_preserves_fastMean
    (β : UnitAddCircle → Cell → ℝ) (f : Cell → ℝ)
    (hβ : ∀ u, SmoothPeriodicScalar (fun x => (β u x : ℂ)))
    (hCont : ∀ x, Continuous (fun u => β u x))
    (hDCont : ∀ x, Continuous (fun u => realCoordinateDeriv 0 (β u) x))
    {B : ℝ} (hB : ∀ u x, |realCoordinateDeriv 0 (β u) x| ≤ B)
    (hMean : ∀ x, (∫ u : UnitAddCircle, β u x) = 0) (x : Cell) :
    (∫ u : UnitAddCircle, axialDensityCorrection (β u) f x) = 0 := by
  have hDMean := realCoordinateDeriv_zero_fastMean β hβ hCont hDCont hB hMean x
  unfold axialDensityCorrection
  rw [integral_div,integral_add]
  · rw [integral_mul_const,integral_mul_const,hDMean,hMean,zero_mul,zero_mul,add_zero,zero_div]
  · exact ((hDCont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _
  · exact ((hCont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _

end PeriodicAcoustic.Class41
