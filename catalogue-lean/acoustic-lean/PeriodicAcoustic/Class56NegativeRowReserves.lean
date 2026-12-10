import PeriodicAcoustic.Class56NegativeDominantRows

/-! Concrete negative-side row reserves in the divided signed pairing.
The four-row estimate also keeps a strict lower bound on the whole
negative outer block. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

/-- The constant and dominant terms of the negative outer block after
division by the imaginary axial parameter 1/2. -/
def negativeOuterConstantDominant (u : formGraph 0) : ℝ :=
  (1/25) * (-(inner ℂ (formGraphValue 0 u) (halfShiftGraphMomentum u)).re) +
    (49/50) * (-(inner ℂ (stencilOperator (squareStencil 0) (formGraphValue 0 u))
      (stencilOperator (squareStencil 0) (halfShiftGraphMomentum u))).re)

private theorem negative_axialRow_component_bounds (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    let f := formGraphValue 0 u
    let x (r : ℤ) := ‖axialL2Projection r f‖^2
    let y (r : ℤ) := ‖axialL2Projection r (characterFactorValue (-g 2 0 1) 1 f)‖^2
    (3/2)*x (-2)+(5/2)*x (-3) ≤ -(inner ℂ f (halfShiftGraphMomentum u)).re ∧
      (1/2)*x (-2)+(3/2)*x (-3)+(5/2)*y (-4)+(7/2)*y (-5) ≤
        -(inner ℂ (stencilOperator (squareStencil 0) f)
          (stencilOperator (squareStencil 0) (halfShiftGraphMomentum u))).re := by
  let f := formGraphValue 0 u
  have hFirstTwo := negativeHalfShift_axialRows_le u hu ({-2,-3} : Finset ℤ)
  have hFour := dominantReflectedFactor_firstFourRowBound u hu
  have hSet : Finset.Icc (-5 : ℤ) (-2) = {-2,-3,-4,-5} := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hSet] at hFour
  norm_num [Finset.sum_insert] at hFirstTwo hFour
  rw [dominantReflectedFactor_axialProjection_eq_of_firstTwo (-2) (by norm_num) _ hu,
    dominantReflectedFactor_axialProjection_eq_of_firstTwo (-3) (by norm_num) _ hu] at hFour
  exact ⟨hFirstTwo,by simpa only [add_assoc] using hFour⟩

/-- The first two reflected outer rows have the source coefficients
0.55 and 1.57, before restoring the boundary links. -/
theorem negativeOuterConstantDominant_firstTwo (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    (11/20 : ℝ)*‖axialL2Projection (-2) (formGraphValue 0 u)‖^2 +
      (157/100 : ℝ)*‖axialL2Projection (-3) (formGraphValue 0 u)‖^2 ≤
      negativeOuterConstantDominant u := by
  obtain ⟨hBase,hDominant⟩ := negative_axialRow_component_bounds u hu
  have hB := mul_le_mul_of_nonneg_left hBase (show 0 ≤ (1/25 : ℝ) by norm_num)
  have hD := mul_le_mul_of_nonneg_left hDominant (show 0 ≤ (49/50 : ℝ) by norm_num)
  unfold negativeOuterConstantDominant
  nlinarith only [hB,hD,
    sq_nonneg ‖axialL2Projection (-4) (characterFactorValue (-g 2 0 1) 1 (formGraphValue 0 u))‖,
    sq_nonneg ‖axialL2Projection (-5) (characterFactorValue (-g 2 0 1) 1 (formGraphValue 0 u))‖]

private theorem norm_sq_le_twice_add_sq_and_right_sq (x y : CellL2) :
    ‖x‖^2 ≤ 2*‖x+y‖^2+2*‖y‖^2 := by
  have h := norm_sub_le (x+y) y
  rw [add_sub_cancel_right] at h
  have hSq := (sq_le_sq₀ (norm_nonneg x) (add_nonneg (norm_nonneg (x+y)) (norm_nonneg y))).mpr h
  nlinarith only [hSq, sq_nonneg (‖x+y‖-‖y‖)]

private theorem negative_farRow_norm_sq_le (r : ℤ) (f : CellL2) :
    ‖axialL2Projection r f‖^2 ≤
      2*‖axialL2Projection r (characterFactorValue (-g 2 0 1) 1 f)‖^2 +
        2*‖axialL2Projection (r+2) f‖^2 := by
  rw [dominantReflectedFactor_axialProjection]
  have h := norm_sq_le_twice_add_sq_and_right_sq (axialL2Projection r f)
    (characterL2Mul (-g 2 0 1) (axialL2Projection (r+2) f))
  rw [Class38.characterL2Mul_norm_eq] at h
  exact h

/-- The negative outer block can pay its 0.15 boundary debit, keep
0.1 on each of its first four rows, and still bound the entire block
by a strict multiple of its squared L² norm. -/
theorem negativeOuterConstantDominant_firstFour (u : formGraph 0)
    (hu : AxialL2SupportedOn (Iic (-2 : ℤ)) (formGraphValue 0 u)) :
    let f := formGraphValue 0 u
    let x (r : ℤ) := ‖axialL2Projection r f‖^2
    (3/20)*x (-2)+(1/10)*(x (-2)+x (-3)+x (-4)+x (-5))+(3/100)*‖f‖^2 ≤
      negativeOuterConstantDominant u := by
  let f := formGraphValue 0 u
  obtain ⟨hBase,hDominant⟩ := negative_axialRow_component_bounds u hu
  have hB := mul_le_mul_of_nonneg_left hBase (show 0 ≤ (1/50 : ℝ) by norm_num)
  have hM := mul_le_mul_of_nonneg_left (negativeHalfShift_norm_sq_lower u hu)
    (show 0 ≤ (1/50 : ℝ) by norm_num)
  have hD := mul_le_mul_of_nonneg_left hDominant (show 0 ≤ (49/50 : ℝ) by norm_num)
  have hFour := negative_farRow_norm_sq_le (-4) f
  have hFive := negative_farRow_norm_sq_le (-5) f
  norm_num at hFour hFive
  dsimp only [negativeOuterConstantDominant]
  nlinarith only [hB,hM,hD,hFour,hFive,
    sq_nonneg ‖axialL2Projection (-2) f‖, sq_nonneg ‖axialL2Projection (-3) f‖,
    sq_nonneg ‖axialL2Projection (-4) (characterFactorValue (-g 2 0 1) 1 f)‖,
    sq_nonneg ‖axialL2Projection (-5) (characterFactorValue (-g 2 0 1) 1 f)‖]

end PeriodicAcoustic.Class56
