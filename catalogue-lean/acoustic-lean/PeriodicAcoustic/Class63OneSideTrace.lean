import PeriodicAcoustic.Class63SignedDominantTrace

/-! The actual normalized physical pencil controls the boundary trace
on either of its two separated exterior axial sides. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class37 Class52 Class56

attribute [local instance] circleHaarMeasureSpace

theorem normalizedPencil_axialSide_trace (e : ℝ) (β : Fin 2 → ℝ) (positive : Bool) (u : formGraph 0)
    (hu : AxialL2SupportedOn (axialExteriorSide positive) (formGraphValue 0 u)) :
    (67/50:ℝ)*‖physicalTailChain positive 0 u 0‖^2+(39/20:ℝ)*‖physicalTailChain positive 1 u 0‖^2 ≤
      exteriorSideSign positive*(inner ℂ u (normalizedPencil e β u)).im := by
  let f := formGraphValue 0 u
  let p := halfShiftGraphMomentum u
  let t (j : Fin 5) := (squareWeightNumerator j:ℝ)/200*
    (inner ℂ (stencilOperator (squareStencil j) f) (stencilOperator (squareStencil j) p)).re
  have ht (j : Fin 5) : 0 ≤ exteriorSideSign positive*t j := by
    cases positive with
    | true =>
      have hu' : AxialL2SupportedOn (Set.Ioi (0:ℤ)) f := by
        intro n hn
        apply hu
        change ¬ 0 < n 0 at hn
        change ¬ (2:ℤ) ≤ n 0
        omega
      simp only [exteriorSideSign,ite_true,one_mul,t]
      exact mul_nonneg (by positivity) (literalSquare_normalized_momentum_nonneg j u hu')
    | false =>
      have hu' : AxialL2SupportedOn (Set.Iic (-2:ℤ)) f := by
        intro n hn
        apply hu
        change ¬ n 0 ≤ (-2:ℤ) at hn
        change ¬ n 0 ≤ (-3:ℤ)
        omega
      simp only [exteriorSideSign,Bool.false_eq_true,ite_false,neg_one_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (literalSquare_normalized_momentum_nonpos j u hu'))
  have hS : exteriorSideSign positive*t 0 ≤ exteriorSideSign positive*(∑ j, t j) := by
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ 0)
  have hDom : t 0 = (49/100)*(inner ℂ (characterFactorValue (dominantTailDirection positive) 1 f)
      (characterFactorValue (dominantTailDirection positive) 1 p)).re := by
    cases positive with
    | true =>
      simp [t,squareWeightNumerator,dominantTailDirection,dominantStencilOperator_eq_characterFactor]
      norm_num
    | false =>
      simp [t,squareWeightNumerator,dominantTailDirection,dominantSquare_inner_eq_reflectedFactor]
      norm_num
  have h := physicalDominantJacobiSquareForm_ge_boundary positive u
  rw [← signedPhysicalDominant_eq_chains positive u hu] at h
  rw [normalizedPencil_im_eq_stencil_squares]
  change _ ≤ exteriorSideSign positive*((1/50)*(inner ℂ f p).re+(∑ j, t j))
  change _ ≤ exteriorSideSign positive*((1/50)*(inner ℂ f p).re+(49/100)*
      (inner ℂ (characterFactorValue (dominantTailDirection positive) 1 f)
        (characterFactorValue (dominantTailDirection positive) 1 p)).re) at h
  rw [← hDom] at h
  rw [mul_add] at h ⊢
  linarith only [h,hS]

end PeriodicAcoustic.Class63
