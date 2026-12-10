import PeriodicAcoustic.Class56NegativeSquareSigns
import PeriodicAcoustic.Class56DominantRowSigns

/-! The exact reflected dominant square and the first four negative
axial rows of its physical signed momentum sum. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

/-- Retaining a finite selection of rows in a nonnegative weighted sum
supported on the negative outer block. -/
theorem weighted_axialRows_le_of_negativeSupport (f : CellL2)
    (hf : AxialL2SupportedOn (Iic (-2 : ℤ)) f) (w : ℤ → ℝ)
    (hw : ∀ r ≤ -2, 0 ≤ w r) (J : Finset ℤ) {A : ℝ}
    (hA : HasSum (fun n : Index => w (n 0)*‖mFourierCoeff f n‖^2) A) :
    (∑ r ∈ J, w r*‖axialL2Projection r f‖^2) ≤ A := by
  let a (r : ℤ) (n : Index) := w r*‖mFourierCoeff (axialL2Projection r f) n‖^2
  have ha (r : ℤ) : HasSum (a r) (w r*‖axialL2Projection r f‖^2) := by
    have h : HasSum (fun n : Index => ‖mFourierCoeff (axialL2Projection r f) n‖^2)
        (‖axialL2Projection r f‖^2) := by
      rw [← mass_eq_norm,mass_fourierCoeff]
      exact hasSum_sq_mFourierCoeff _
    exact h.mul_left _
  have hx : HasSum (fun n => ∑ r ∈ J, a r n) (∑ r ∈ J, w r*‖axialL2Projection r f‖^2) :=
    hasSum_sum (fun r _ => ha r)
  rw [← hx.tsum_eq,← hA.tsum_eq]
  apply hx.summable.tsum_le_tsum _ hA.summable
  intro n
  have hTerm (r : ℤ) : a r n = if n 0 = r then w r*‖mFourierCoeff f n‖^2 else 0 := by
    by_cases hr : n 0 = r <;> simp [a, axialL2Projection_coeff, hr]
  simp_rw [hTerm]
  rw [Finset.sum_ite_eq]
  by_cases hp : n 0 ∈ J
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]
    by_cases hn : n 0 ∈ Iic (-2 : ℤ)
    · exact mul_nonneg (hw _ hn) (sq_nonneg _)
    · simp [hf n hn]

private theorem negativeHalfShift_hasSum (u : formGraph 0) :
    HasSum (fun n : Index => (-(n 0 : ℝ)-1/2)*‖mFourierCoeff (formGraphValue 0 u) n‖^2)
      (-(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re) := by
  apply (halfShiftGraphMomentum_real_hasSum u).neg.congr_fun
  intro n
  ring

/-- The constant square gives the exact negative outer row weights. -/
theorem negativeHalfShift_axialRows_le (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) (J : Finset ℤ) :
    (∑ r ∈ J, (-(r : ℝ)-1/2)*‖axialL2Projection r (formGraphValue 0 u)‖^2) ≤
      -(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re := by
  exact weighted_axialRows_le_of_negativeSupport _ hu (fun r => -(r : ℝ)-1/2) (fun r hr => by
    have hr' : (r : ℝ) ≤ -2 := by exact_mod_cast hr
    linarith only [hr']) J (negativeHalfShift_hasSum u)

theorem negativeHalfShift_norm_sq_lower (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (3/2 : ℝ)*‖formGraphValue 0 u‖^2 ≤
      -(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re := by
  let f := formGraphValue 0 u
  have hMass : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
    rw [← mass_eq_norm,mass_fourierCoeff]
    exact hasSum_sq_mFourierCoeff _
  have hLeft := hMass.mul_left (3/2 : ℝ)
  have hRight := negativeHalfShift_hasSum u
  rw [← hLeft.tsum_eq,← hRight.tsum_eq]
  apply hLeft.summable.tsum_le_tsum _ hRight.summable
  intro n
  by_cases hn : n 0 ∈ Iic (-2 : ℤ)
  · have hn' : (n 0 : ℝ) ≤ -2 := by exact_mod_cast (show n 0 ≤ (-2 : ℤ) from hn)
    exact mul_le_mul_of_nonneg_right (by linarith only [hn']) (sq_nonneg _)
  · have hz : mFourierCoeff f n = 0 := hu n hn
    simp [f, hz]

theorem dominantReflectedFactor_axialProjection (r : ℤ) (f : CellL2) :
    axialL2Projection r (characterFactorValue (-g 2 0 1) 1 f) =
      axialL2Projection r f+characterL2Mul (-g 2 0 1) (axialL2Projection (r+2) f) := by
  rw [axialL2Projection_characterFactor, one_smul]
  rfl

private theorem axialL2Projection_eq_zero_of_negativeSupport (f : CellL2) (r : ℤ)
    (hr : -1 ≤ r) (hf : AxialL2SupportedOn (Iic (-2 : ℤ)) f) :
    axialL2Projection r f = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff,map_zero]
  by_cases hn : n 0 = r
  · have hn' : n 0 ∉ Iic (-2 : ℤ) := by
      change ¬ n 0 ≤ (-2 : ℤ)
      omega
    simp [hn,hf n hn']
  · simp [hn]

/-- The reversed dominant hop leaves the two closest negative outer
rows, −2 and −3, unchanged. -/
theorem dominantReflectedFactor_axialProjection_eq_of_firstTwo (r : ℤ) (hr : -3 ≤ r)
    (f : CellL2) (hf : AxialL2SupportedOn (Iic (-2 : ℤ)) f) :
    axialL2Projection r (characterFactorValue (-g 2 0 1) 1 f) = axialL2Projection r f := by
  rw [dominantReflectedFactor_axialProjection,
    axialL2Projection_eq_zero_of_negativeSupport f (r+2) (by omega) hf,
    map_zero, add_zero]

/-- The original dominant square retains exactly the reflected
weights 1/2, 3/2, 5/2 and 7/2 on the first four negative outer rows. -/
theorem dominantReflectedFactor_firstFourRowBound (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (∑ r ∈ Finset.Icc (-5 : ℤ) (-2), (-(r : ℝ)-3/2)*
      ‖axialL2Projection r (characterFactorValue (-g 2 0 1) 1 (formGraphValue 0 u))‖^2) ≤
      -(inner ℂ (stencilOperator (squareStencil 0) (formGraphValue 0 u))
        (stencilOperator (squareStencil 0) (halfShiftGraphMomentum u))).re := by
  rw [dominantSquare_inner_eq_reflectedFactor]
  let f := characterFactorValue (-g 2 0 1) 1 (formGraphValue 0 u)
  have hf : AxialL2SupportedOn (Iic (-2 : ℤ)) f :=
    characterFactor_negativeSupport (-g 2 0 1) 1 (by decide +kernel) _ hu
  have h := (characterFactor_normalized_momentum_hasSum (-g 2 0 1) 1 (by norm_num) u).neg
  have h' : HasSum (fun n : Index => (-(n 0 : ℝ)-3/2)*‖mFourierCoeff f n‖^2)
      (-(inner ℂ f (characterFactorValue (-g 2 0 1) 1 (halfShiftGraphMomentum u))).re) := by
    apply h.congr_fun
    intro n
    change (-(n 0 : ℝ)-3/2)*‖mFourierCoeff f n‖^2 =
      -(((n 0 : ℝ)+1/2-((-2 : ℤ) : ℝ)/2)*‖mFourierCoeff f n‖^2)
    push_cast
    ring
  exact weighted_axialRows_le_of_negativeSupport f hf (fun r => -(r : ℝ)-3/2) (fun r hr => by
    have hr' : (r : ℝ) ≤ -2 := by exact_mod_cast hr
    linarith only [hr']) _ h'

end PeriodicAcoustic.Class56
