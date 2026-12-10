import PeriodicAcoustic.Class56NegativeRowReserves
import PeriodicAcoustic.Class56PhysicalImaginary

/-! Negative outer row bounds for the actual normalized complex pencil. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class43 Class52

attribute [local instance] circleHaarMeasureSpace

/-- In the negative block, discarding the other nonpositive square
pairings leaves the constant and dominant terms of the divided form. -/
theorem negativeOuterConstantDominant_le_normalizedPencil (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    negativeOuterConstantDominant u ≤ -2*(inner ℂ u (normalizedPencil e β u)).im := by
  let f := formGraphValue 0 u
  let p := halfShiftGraphMomentum u
  let σ (j : Fin 5) := (inner ℂ (stencilOperator (squareStencil j) f)
    (stencilOperator (squareStencil j) p)).re
  have hSum := Finset.single_le_sum
    (f := fun j : Fin 5 => (squareWeightNumerator j : ℝ)/200*(-σ j))
    (fun j _ => mul_nonneg (by positivity) (neg_nonneg.mpr (literalSquare_normalized_momentum_nonpos j u hu)))
    (Finset.mem_univ (0 : Fin 5))
  change (98 : ℝ)/200*(-σ 0) ≤ _ at hSum
  simp_rw [mul_neg] at hSum
  rw [Finset.sum_neg_distrib] at hSum
  rw [normalizedPencil_im_eq_stencil_squares]
  change (1/25)*(-(inner ℂ f p).re)+(49/50)*(-σ 0) ≤
    -2*((1/50)*(inner ℂ f p).re + ∑ j : Fin 5, (squareWeightNumerator j : ℝ)/200*σ j)
  linarith only [hSum]

/-- First two negative outer rows in the undivided physical pairing. -/
theorem normalizedPencil_negativeOuter_firstTwo (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (11/40 : ℝ)*‖axialL2Projection (-2) (formGraphValue 0 u)‖^2 +
      (157/200 : ℝ)*‖axialL2Projection (-3) (formGraphValue 0 u)‖^2 ≤
      -(inner ℂ u (normalizedPencil e β u)).im := by
  linarith only [negativeOuterConstantDominant_firstTwo u hu,
    negativeOuterConstantDominant_le_normalizedPencil e β u hu]

/-- Four negative outer rows and a strict full-block reserve in the
undivided pairing, including the same-sign boundary debit. -/
theorem normalizedPencil_negativeOuter_firstFour_after_debit (e : ℝ) (β : TransversePhase)
    (u : formGraph 0) (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    let f := formGraphValue 0 u
    let x (r : ℤ) := ‖axialL2Projection r f‖^2
    (3/40)*x (-2)+(1/20)*(x (-2)+x (-3)+x (-4)+x (-5))+(3/200)*‖f‖^2 ≤
      -(inner ℂ u (normalizedPencil e β u)).im := by
  dsimp only
  linarith only [negativeOuterConstantDominant_firstFour u hu,
    negativeOuterConstantDominant_le_normalizedPencil e β u hu]

end PeriodicAcoustic.Class56
