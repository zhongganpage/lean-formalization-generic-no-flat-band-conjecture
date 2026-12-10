import PeriodicAcoustic.Class59HorizontalLineGap
import PeriodicAcoustic.Class59NonhorizontalLineGap
import PeriodicAcoustic.Class59MaterialBounds

/-! The literal pointwise line and mean inequalities transferred to the
physical transverse Fourier operators. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class59

/-- The literal gap holds pointwise on every tested line. -/
theorem retainedMatrixOnLine_gap (k : Fin 5) (y : Class43.TransverseCell) (u : RetainedRow → ℂ) :
    (∑ i : RetainedRow, (gap (i.1.castAdd 2) : ℝ)*‖u i‖^2) ≤
      (star u ⬝ᵥ (retainedMatrixOnLine k y *ᵥ u)).re := by
  by_cases hk₀ : k = 0
  · subst k
    exact retainedMatrixOnLine_horizontal_gap y u
  by_cases hk₁ : k = 1
  · subst k
    rw [retainedMatrixOnLine_twice_horizontal]
    exact retainedMatrixOnLine_horizontal_gap y u
  exact retainedMatrixOnLine_nonhorizontal_gap k hk₀ hk₁ y u

theorem retainedMatrixOnLine_eq_symbol (k : Fin 5) (y : Class43.TransverseCell) :
    retainedMatrixOnLine k y =
      transverseMaterialSymbol (retainedComplexCoefficient 0)
        (fun q => if shiftDet k q = 0 then retainedComplexCoefficient (resonantShift q) else 0) y := by
  ext i j
  rw [retainedMatrixOnLine_eq_directional]
  simp only [transverseMaterialSymbol,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply congrArg (retainedComplexCoefficient 0 i j + ·)
  apply Finset.sum_congr rfl
  intro q _
  have he : lineKeeps k (resonantShift q) ↔ shiftDet k q = 0 := Iff.rfl
  by_cases h : shiftDet k q = 0
  · have hK := he.mpr h
    simp only [h,hK,ite_true,retainedComplexCoefficient_neg]
    ring
  · have hK : ¬ lineKeeps k (resonantShift q) := fun hK => h (he.mp hK)
    rw [ite_eq_right hK, ite_eq_right h]
    simp

/-- Every literal line compression of the retained signed matrix has
the prescribed reflected-pair gap in physical Fourier space. -/
theorem retainedLineFourierOperator_ge_gap (k : Fin 5) (u : RetainedBlocks) :
    retainedGapForm u ≤ (inner ℂ (retainedLineFourierOperator k u) u).re := by
  let A (q : Fin 5) : RetainedMatrix :=
    if shiftDet k q = 0 then retainedComplexCoefficient (resonantShift q) else 0
  have h (y : Class43.TransverseCell) (v : RetainedRow → ℂ) :
      (∑ i, (gap (i.1.castAdd 2) : ℝ)*‖v i‖^2) ≤
        (star v ⬝ᵥ (transverseMaterialSymbol (retainedComplexCoefficient 0) A y *ᵥ v)).re := by
    rw [← retainedMatrixOnLine_eq_symbol k y]
    exact retainedMatrixOnLine_gap k y v
  have hA (q : Fin 5) : blockCLM (A q) =
      if shiftDet k q = 0 then retainedDirectionalBlock q else 0 := by
    by_cases hd : shiftDet k q = 0 <;> simp [A,hd,retainedDirectionalBlock]
  have hOp : transverseMaterialOperator (blockCLM (retainedComplexCoefficient 0))
      (fun q => blockCLM (A q)) = retainedLineFourierOperator k := by
    rw [funext hA]
    rfl
  rw [← hOp]
  exact transverseMaterialOperator_ge_of_pointwise _ A (fun i => (gap (i.castAdd 2) : ℝ)) h u

/-- Singleton high components use the mean, which has the same gap. -/
theorem retainedConstantBlock_ge_gap (u : RetainedBlocks) :
    retainedGapForm u ≤ (inner ℂ (transverseDiagonalBlock retainedConstantBlock u) u).re := by
  have h (y : Class43.TransverseCell) (v : RetainedRow → ℂ) :
      (∑ i, (gap (i.1.castAdd 2) : ℝ)*‖v i‖^2) ≤
        (star v ⬝ᵥ (transverseMaterialSymbol (retainedComplexCoefficient 0) (fun _ => 0) y *ᵥ v)).re := by
    simpa [transverseMaterialSymbol] using retainedMeanMatrix_gap v
  have hU : transverseMaterialOperator retainedConstantBlock (fun _ => 0) =
      transverseDiagonalBlock retainedConstantBlock := by
    apply ContinuousLinearMap.ext
    intro v
    apply lp.ext
    funext m
    rw [transverseMaterialOperator_apply, transverseDiagonalBlock_apply]
    simp
  have hZ : (fun _ : Fin 5 => blockCLM (0 : RetainedMatrix)) = fun _ => 0 := by
    funext q
    simp
  have hOp := transverseMaterialOperator_ge_of_pointwise _
    (fun _ => 0) (fun i => (gap (i.castAdd 2) : ℝ)) h u
  rw [hZ, show blockCLM (retainedComplexCoefficient 0) = retainedConstantBlock from rfl, hU] at hOp
  exact hOp

end PeriodicAcoustic.Class59
