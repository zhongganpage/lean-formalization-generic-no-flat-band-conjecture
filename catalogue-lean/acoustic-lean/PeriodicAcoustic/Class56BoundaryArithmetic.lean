import PeriodicAcoustic.Class56CutoffArithmetic

/-! Exact rational majorants for the six Class 56 rows and their ten-row
input. The square-root roundings are directed upward. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class56

def sixRowLabel (i : Fin 6) : ℤ := (i.val:ℤ)-3
def tenRowLabel (i : Fin 10) : ℤ := (i.val:ℤ)-5

def shiftedAxialMomentum (n : ℤ) : ℂ :=
  ((n:ℂ)+(1/2:ℂ))+(1/2:ℂ)*Complex.I

def rowMomentumSquare (n : ℤ) : ℚ := ((n:ℚ)+1/2)^2+1/4

theorem norm_shiftedAxialMomentum_sq (n : ℤ) :
    ‖shiftedAxialMomentum n‖^2 = (rowMomentumSquare n : ℝ) := by
  rw [Complex.sq_norm]
  unfold shiftedAxialMomentum rowMomentumSquare
  norm_num [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,
    Complex.mul_re,Complex.mul_im,pow_two]

/-- Upward rational roundings of the five reflected momentum norms. -/
def roundedMomentum (n : ℤ) : ℚ :=
  let j := if n < 0 then -n-1 else n
  if j = 0 then 708/1000 else if j = 1 then 1582/1000 else if j = 2 then 2550/1000
  else if j = 3 then 3536/1000 else 4528/1000

theorem roundedMomentum_nonneg (n : ℤ) : 0 ≤ roundedMomentum n := by
  have h (j : ℤ) : (0:ℚ) ≤
      (if j = 0 then 708/1000 else if j = 1 then 1582/1000 else if j = 2 then 2550/1000
        else if j = 3 then 3536/1000 else 4528/1000) := by
    split_ifs <;> norm_num
  exact h _

private theorem rowMomentumSquare_le_roundedMomentum_sq :
    ∀ j : Fin 10, rowMomentumSquare (tenRowLabel j) ≤ (roundedMomentum (tenRowLabel j))^2 := by
  decide +kernel

theorem norm_shiftedAxialMomentum_le_roundedMomentum (j : Fin 10) :
    ‖shiftedAxialMomentum (tenRowLabel j)‖ ≤ (roundedMomentum (tenRowLabel j) : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast roundedMomentum_nonneg (tenRowLabel j))).mp
  rw [norm_shiftedAxialMomentum_sq]
  exact_mod_cast rowMomentumSquare_le_roundedMomentum_sq j

/-- Full first and second harmonics are retained inside each outer
sign. Only the mean is restored on the adjacent interblock links. -/
def sameOuterSign (r s : ℤ) : Bool :=
  decide ((1 ≤ r ∧ 1 ≤ s) ∨ (r ≤ -2 ∧ s ≤ -2))

/-- A rational entry envelope for the retained reference row operator. -/
def referenceRowEntryCap (r s : ℤ) : ℚ :=
  if r = s then (23/10)*rowMomentumSquare r
  else if sameOuterSign r s then
    (if (r-s).natAbs = 1 then 1/2 else if (r-s).natAbs = 2 then 49/100 else 0)*
      roundedMomentum r*roundedMomentum s
  else if (r-s).natAbs = 1 then (3/40)*roundedMomentum r*roundedMomentum s
  else 0

/-- The published row-sum allowances in the original row order. -/
def referenceRowSumCap : Fin 6 → ℚ :=
  ![2714/100,1060/100,128/100,128/100,1060/100,2714/100]

/-- The published column-sum allowances, including the two extra
columns on each side. -/
def referenceColumnSumCap : Fin 10 → ℚ :=
  ![567/100,725/100,2714/100,1060/100,128/100,128/100,1060/100,2714/100,725/100,567/100]

theorem referenceRow_sums :
    ∀ i : Fin 6, (∑ j : Fin 10, referenceRowEntryCap (sixRowLabel i) (tenRowLabel j)) <
      referenceRowSumCap i := by
  decide +kernel

theorem referenceColumn_sums :
    ∀ j : Fin 10, (∑ i : Fin 6, referenceRowEntryCap (sixRowLabel i) (tenRowLabel j)) <
      referenceColumnSumCap j := by
  decide +kernel

theorem referenceRowSumCap_le : ∀ i : Fin 6, referenceRowSumCap i ≤ 2714/100 := by
  decide +kernel

theorem referenceColumnSumCap_le : ∀ j : Fin 10, referenceColumnSumCap j ≤ 2714/100 := by
  decide +kernel

/-- The omitted cross row majorant after removing the first-harmonic
mean and retaining the two full outer compressions. -/
def omittedRowEntryCap (r s : ℤ) : ℚ :=
  if sameOuterSign r s then 0
  else (if (r-s).natAbs = 1 then 23/40 else if (r-s).natAbs = 2 then 49/100 else 0)*
    roundedMomentum r*roundedMomentum s

def omittedRowSumCap : ℚ := 237/100

theorem omittedRow_sums :
    ∀ i : Fin 6, (∑ j : Fin 6, omittedRowEntryCap (sixRowLabel i) (sixRowLabel j)) <
      omittedRowSumCap := by
  decide +kernel

theorem omittedColumn_sums :
    ∀ j : Fin 6, (∑ i : Fin 6, omittedRowEntryCap (sixRowLabel i) (sixRowLabel j)) <
      omittedRowSumCap := by
  decide +kernel

/-- The first two normalized positive-side row reserves from the
constant and dominant squares. -/
theorem firstTwoDominantRowReserves :
    (1/25:ℚ)*(3/2)+(49/50)*(3/2-1) = 55/100 ∧
    (1/25:ℚ)*(5/2)+(49/50)*(5/2-1) = 157/100 := by
  norm_num

theorem restoredRowReserves :
    (55/100:ℚ)-15/100 = 2/5 ∧
    (1:ℚ)-15/100-3/40 = 31/40 := by
  norm_num

/-- Keeping one fifth of a preceding row and one fifth of its dominant
square gives the extra tenth needed for the ten-row estimate. -/
theorem nextRow_reserve {x y z : ℝ} (h : z ≤ 2*x+2*y) :
    (1/10)*z ≤ (1/5)*x+(1/5)*y := by
  linarith only [h]

end PeriodicAcoustic.Class56
