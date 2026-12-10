import PeriodicAcoustic.Class59RectangleTrial

/-! The actual retained operator applied to the two nonzero axial rows
of the rectangle trial. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PeriodicAcoustic.Class59

def rectangleSideCoordinate (s : Bool) : ℤ := if s then 1 else 0

private theorem rectangleMode_add_shift (a b : ℤ) (i : Fin 5) :
    rectangleMode a b+resonantShift i =
      rectangleMode (a+resonantShift i 0) (b+resonantShift i 1) := by
  funext j
  fin_cases j <;> simp [rectangleMode]

private theorem rectangleMode_sub_shift (a b : ℤ) (i : Fin 5) :
    rectangleMode a b-resonantShift i =
      rectangleMode (a-resonantShift i 0) (b-resonantShift i 1) := by
  funext j
  fin_cases j <;> simp [rectangleMode]

private def rectangleDirectionalTerm (c : ℤ → ℝ) (a : ℤ) (s : Bool) (k : Fin 5) : ℂ :=
  let m := rectangleMode a (rectangleSideCoordinate s)
  Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) (retainedComplexCoefficient (resonantShift k))
      (rectangleTrialValue c (m-resonantShift k)) (rectangleRow s) +
  Matrix.toEuclideanCLM (n := RetainedRow) (𝕜 := ℂ) (retainedComplexCoefficient (-resonantShift k))
      (rectangleTrialValue c (m+resonantShift k)) (rectangleRow s)

private def rectangleDirectionExpected (c : ℤ → ℝ) (a : ℤ) (s : Bool) (k : Fin 5) : ℂ :=
  if k = 0 then (if s then (3/2 : ℂ) else -3/10)*((c (a-1) : ℂ)+(c (a+1) : ℂ))
  else if k = 4 then (if s then (147/100 : ℂ) else -147/100)*(c a : ℂ)
  else 0

private theorem rectangleDirectionalTerm_eq (c : ℤ → ℝ) (a : ℤ) (s : Bool) (k : Fin 5) :
    rectangleDirectionalTerm c a s k = rectangleDirectionExpected c a s k := by
  have hC : rectangleCenterRow = rectangleRow false := rfl
  have hO : rectangleOuterRow = rectangleRow true := rfl
  simp only [rectangleDirectionalTerm,rectangleMode_sub_shift,rectangleMode_add_shift,
    matrix_apply_rectangleTrialValue,hC,hO,rectanglePositive_coefficient,rectangleNegative_coefficient]
  fin_cases k <;> cases s <;>
    norm_num [rectangleDirectionExpected,rectangleSideCoordinate,resonantShift,
      rectangleCrossDirectionQ,rectangleDiagonalDirectionQ,Fin.ext_iff]
  all_goals ring

private theorem rectangleDirectionalSum (c : ℤ → ℝ) (a : ℤ) (s : Bool) :
    (∑ k, rectangleDirectionalTerm c a s k) =
      (if s then (3/2 : ℂ) else -3/10)*((c (a-1) : ℂ)+(c (a+1) : ℂ)) +
        (if s then (147/100 : ℂ) else -147/100)*(c a : ℂ) := by
  simp_rw [rectangleDirectionalTerm_eq]
  have hS : ({0,4} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hS (fun k _ hk => by
    have h₀ : k ≠ 0 := fun h => hk (by simp [h])
    have h₄ : k ≠ 4 := fun h => hk (by simp [h])
    simp [rectangleDirectionExpected,h₀,h₄])]
  rw [Finset.sum_pair (show (0:Fin 5) ≠ 4 by decide)]
  simp [rectangleDirectionExpected,Fin.ext_iff]

private theorem rectangleConstantTerm (c : ℤ → ℝ) (a : ℤ) (s : Bool) :
    retainedConstantBlock (rectangleTrialValue c (rectangleMode a (rectangleSideCoordinate s)))
      (rectangleRow s) = (if s then (-241/50 : ℂ) else 33/20)*(c a : ℂ) := by
  have hC : rectangleCenterRow = rectangleRow false := rfl
  have hO : rectangleOuterRow = rectangleRow true := rfl
  rw [retainedConstantBlock,matrix_apply_rectangleTrialValue,hC,hO]
  simp only [rectangleMean_coefficient]
  cases s <;> norm_num [rectangleSideCoordinate,rectangleDiagonalMeanQ]

/-- Exact Fourier coefficient at the active reflected row of each
transverse row of the witness rectangle. -/
theorem retainedFourierOperator_rectangleTrial_at (c : ℤ → ℝ)
    (hc : ∀ n, ¬ (-8 ≤ n ∧ n ≤ 8) → c n = 0) (a : ℤ) (s : Bool) :
    retainedFourierOperator (rectangleTrial c hc) (rectangleMode a (rectangleSideCoordinate s))
        (rectangleRow s) =
      (if s then (-335/100 : ℂ) else 18/100)*(c a : ℂ) +
        (if s then (3/2 : ℂ) else -3/10)*((c (a-1) : ℂ)+(c (a+1) : ℂ)) := by
  rw [retainedFourierOperator,transverseMaterialOperator_apply]
  simp only [retainedDirectionalBlock_adjoint]
  simp only [PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,rectangleTrial_apply,retainedDirectionalBlock]
  change retainedConstantBlock (rectangleTrialValue c (rectangleMode a (rectangleSideCoordinate s)))
      (rectangleRow s) + (∑ k, rectangleDirectionalTerm c a s k) = _
  rw [rectangleConstantTerm,rectangleDirectionalSum]
  cases s <;> (norm_num; ring)

end PeriodicAcoustic.Class59
