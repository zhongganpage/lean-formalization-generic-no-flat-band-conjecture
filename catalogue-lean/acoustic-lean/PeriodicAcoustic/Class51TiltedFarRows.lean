import PeriodicAcoustic.Class51ComparisonArithmetic

/-! Rowwise Young bounds for the separated Class 51 chains with distant
conserved labels. Only the two rows at axial offset ±1 can lose diagonal mass. -/

noncomputable section

namespace PeriodicAcoustic.Class51

open Class50

private theorem cast_sq_ge {t n : ℤ} (ht : 0 ≤ t) (hn : t ≤ n ∨ n ≤ -t) :
    (t : ℝ)^2 ≤ (n : ℝ)^2 := by
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast ht
  rcases hn with h | h
  · have hR : (t : ℝ) ≤ n := by exact_mod_cast h
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-t by linarith)
      (show 0 ≤ (n : ℝ)+t by linarith)]
  · have hR : (n : ℝ) ≤ -(t : ℝ) := by exact_mod_cast h
    nlinarith only [mul_nonneg (show 0 ≤ -(n : ℝ)-t by linarith)
      (show 0 ≤ -(n : ℝ)+t by linarith)]

private theorem diagonal_ge {L a : ℝ} {w n : ℤ} (hn : n ≠ 0)
    (h : (a-4)*(n : ℝ)^2 ≤ ((n : ℝ)+(w : ℝ))^2-L) :
    a ≤ tiltedDiagonal L w n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd := (le_div_iff₀ (sq_pos_of_ne_zero hnR)).mpr h
  unfold tiltedDiagonal
  linarith only [hd]

/-- Outside the two distinguished rows, the normalized tilted diagonal
retains the full value 4 at every comparison level up to 4. -/
theorem tiltedDiagonal_ge_four_of_off_center {L : ℝ} (hL : L ≤ 4)
    {w n : ℤ} (hn : n ≠ 0) (hParity : (n+w)%2 = 1)
    (hLower : n ≠ -w-1) (hUpper : n ≠ -w+1) :
    4 ≤ tiltedDiagonal L w n := by
  have hs := cast_sq_ge (t := 3) (n := n+w) (by norm_num) (by omega)
  push_cast at hs
  apply diagonal_ge hn
  norm_num
  linarith only [hL, hs]

private theorem center_square {w n : ℤ} (h : n = -w-1 ∨ n = -w+1) :
    ((n : ℝ)+(w : ℝ))^2 = 1 := by
  rw [← Int.cast_add]
  rcases h with h | h
  · norm_num [show n+w = -1 by omega]
  · norm_num [show n+w = 1 by omega]

/-- The possibly deficient odd rows of a far label are at least 283/75. -/
theorem oddFar_center_diagonal {w n : ℤ} (hw : w ≤ -4 ∨ 4 ≤ w)
    (hn : n = -w-1 ∨ n = -w+1) : (283/75 : ℝ) ≤ tiltedDiagonal (76/25) w n := by
  have hs := cast_sq_ge (t := 3) (n := n) (by norm_num) (by omega)
  have hc := center_square hn
  apply diagonal_ge (by omega)
  norm_num at hs ⊢
  linarith only [hs, hc]

/-- The possibly deficient even rows of a far label are at least 61/16. -/
theorem evenFar_center_diagonal {w n : ℤ} (hw : w ≤ -5 ∨ 5 ≤ w)
    (hn : n = -w-1 ∨ n = -w+1) : (61/16 : ℝ) ≤ tiltedDiagonal 4 w n := by
  have hs := cast_sq_ge (t := 4) (n := n) (by norm_num) (by omega)
  have hc := center_square hn
  apply diagonal_ge (by omega)
  norm_num at hs ⊢
  linarith only [hs, hc]

/-- A single explicit edge allocation works for both distant chains. -/
def farTiltedEdge (w n : ℤ) : ℝ :=
  if n < -w-1 then tiltedCoupling^2/(161/100)
  else if n = -w-1 then tiltedCoupling else 161/100

theorem farTiltedEdge_bounds (w n : ℤ) : 1/4 ≤ farTiltedEdge w n ∧ farTiltedEdge w n ≤ 4 := by
  unfold farTiltedEdge
  split_ifs <;> norm_num [tiltedCoupling]

private theorem farTiltedRow_at_center (w n : ℤ) (hn : n = -w-1 ∨ n = -w+1) :
    tiltedRowCharge (farTiltedEdge w) n ≤ 357/100 := by
  rcases hn with rfl | rfl <;>
    norm_num [tiltedRowCharge, farTiltedEdge, tiltedCoupling,
      show ¬ -w-1 < -w-1 by omega, show -w-1-2 < -w-1 by omega,
      show ¬ -w+1 < -w-1 by omega, show -w+1 ≠ -w-1 by omega,
      show -w+1-2 = -w-1 by omega]

private theorem farTiltedRow_off_center {w n : ℤ} (hParity : (n+w)%2 = 1)
    (hLower : n ≠ -w-1) (hUpper : n ≠ -w+1) :
    tiltedRowCharge (farTiltedEdge w) n ≤ 4 := by
  rcases (show n < -w-1 ∨ -w+1 < n by omega) with hl | hr
  · norm_num [tiltedRowCharge, farTiltedEdge, tiltedCoupling, hl, show n-2 < -w-1 by omega]
  · norm_num [tiltedRowCharge, farTiltedEdge, tiltedCoupling,
      show ¬ n < -w-1 by omega, show ¬ n-2 < -w-1 by omega,
      show n-2 ≠ -w-1 by omega, hLower]

/-- The rowwise bound at 76/25 for all odd labels other than 0 and ±2. -/
theorem oddFar_row_le {w n : ℤ} (hw : w % 2 = 0) (hwFar : w ≤ -4 ∨ 4 ≤ w)
    (hn : n % 2 = 1) :
    tiltedRowCharge (farTiltedEdge w) n ≤ tiltedDiagonal (76/25) w n := by
  by_cases hc : n = -w-1 ∨ n = -w+1
  · exact (farTiltedRow_at_center w n hc).trans
      ((by norm_num : (357/100 : ℝ) ≤ 283/75).trans (oddFar_center_diagonal hwFar hc))
  exact (farTiltedRow_off_center (by omega) (by omega) (by omega)).trans
    (tiltedDiagonal_ge_four_of_off_center (by norm_num) (by omega) (by omega) (by omega) (by omega))

/-- The rowwise bound at 4 for all even labels with absolute value at least 5.
The full edge charge also bounds the restriction that drops the zero row. -/
theorem evenFar_row_le {w n : ℤ} (hw : w % 2 = 1) (hwFar : w ≤ -5 ∨ 5 ≤ w)
    (hn : n % 2 = 0) (hnz : n ≠ 0) :
    tiltedRowCharge (farTiltedEdge w) n ≤ tiltedDiagonal 4 w n := by
  by_cases hc : n = -w-1 ∨ n = -w+1
  · exact (farTiltedRow_at_center w n hc).trans
      ((by norm_num : (357/100 : ℝ) ≤ 61/16).trans (evenFar_center_diagonal hwFar hc))
  exact (farTiltedRow_off_center (by omega) (by omega) (by omega)).trans
    (tiltedDiagonal_ge_four_of_off_center le_rfl hnz (by omega) (by omega) (by omega))

end PeriodicAcoustic.Class51
