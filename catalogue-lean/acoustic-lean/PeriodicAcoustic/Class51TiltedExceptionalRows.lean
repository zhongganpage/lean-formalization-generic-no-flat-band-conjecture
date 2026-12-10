import PeriodicAcoustic.Class51TiltedFarRows

/-! Young allocations that implement the exceptional Class 51 Schur pivots.
The even charges skip the deleted axial zero row. -/

noncomputable section

namespace PeriodicAcoustic.Class51

open Class50

/-- The row charge with the two bonds to the missing zero row dropped. -/
def trimmedTiltedRowCharge (edge : ℤ → ℝ) (n : ℤ) : ℝ :=
  (if n+2 = 0 then 0 else edge n) + (if n-2 = 0 then 0 else tiltedCoupling^2/edge (n-2))

private theorem trimmed_le {edge : ℤ → ℝ} (h : ∀ n, 0 ≤ edge n) (n : ℤ) :
    trimmedTiltedRowCharge edge n ≤ tiltedRowCharge edge n := by
  unfold trimmedTiltedRowCharge tiltedRowCharge
  exact add_le_add (by split <;> simp [h]) (by split <;> simp [div_nonneg (sq_nonneg _) (h _)])

/-- The fixed exceptional odd allocation at conserved label -2. -/
def oddMinusTwoTiltedEdge (n : ℤ) : ℝ :=
  if n ≤ -3 then tiltedCoupling^2
  else if n = -1 then 224/25
  else if n = 1 then 153/100
  else if n = 3 then tiltedCoupling^2/(2649/625-tiltedCoupling^2/(653/200))
  else tiltedCoupling^2/(653/200)

theorem oddMinusTwoTiltedEdge_bounds (n : ℤ) :
    1/4 ≤ oddMinusTwoTiltedEdge n ∧ oddMinusTwoTiltedEdge n ≤ 9 := by
  unfold oddMinusTwoTiltedEdge
  split_ifs <;> norm_num [tiltedCoupling]

theorem oddMinusTwo_row_le (n : ℤ) (hn : n % 2 = 1) :
    tiltedRowCharge oddMinusTwoTiltedEdge n ≤ tiltedDiagonal (76/25) (-2) n := by
  rcases (show n ≤ -3 ∨ n = -1 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ 7 ≤ n by omega)
    with h | rfl | rfl | rfl | rfl | h
  · apply le_trans _ (oddMinusTwo_leftTail n h)
    norm_num [tiltedRowCharge, oddMinusTwoTiltedEdge, tiltedCoupling, h, show n-2 ≤ -3 by omega]
  · norm_num [tiltedRowCharge, oddMinusTwoTiltedEdge, tiltedCoupling, tiltedDiagonal]
  · norm_num [tiltedRowCharge, oddMinusTwoTiltedEdge, tiltedCoupling, tiltedDiagonal]
  · norm_num [tiltedRowCharge, oddMinusTwoTiltedEdge, tiltedCoupling, tiltedDiagonal]
  · norm_num [tiltedRowCharge, oddMinusTwoTiltedEdge, tiltedCoupling, tiltedDiagonal]
  · apply le_trans _ (oddMinusTwo_rightTail n h)
    simp only [tiltedRowCharge, oddMinusTwoTiltedEdge, show ¬ n ≤ -3 by omega,
      show n ≠ -1 by omega, show n ≠ 1 by omega, show n ≠ 3 by omega,
      show ¬ n-2 ≤ -3 by omega, show n-2 ≠ -1 by omega, show n-2 ≠ 1 by omega,
      show n-2 ≠ 3 by omega, ite_false]
    norm_num [tiltedCoupling]

/-- At conserved label -1 the only deficient even row is adjacent to the
missing zero, so it pays one outgoing charge. -/
def evenMinusOneTiltedEdge (n : ℤ) : ℝ := if n ≤ 0 then tiltedCoupling else 161/100

theorem evenMinusOneTiltedEdge_bounds (n : ℤ) :
    1/4 ≤ evenMinusOneTiltedEdge n ∧ evenMinusOneTiltedEdge n ≤ 9 := by
  unfold evenMinusOneTiltedEdge
  split_ifs <;> norm_num [tiltedCoupling]

theorem evenMinusOne_row_le (n : ℤ) (hn : n % 2 = 0) (hnz : n ≠ 0) :
    trimmedTiltedRowCharge evenMinusOneTiltedEdge n ≤ tiltedDiagonal 4 (-1) n := by
  have hpos (m : ℤ) : 0 ≤ evenMinusOneTiltedEdge m :=
    (by norm_num : (0 : ℝ) ≤ 1/4).trans (evenMinusOneTiltedEdge_bounds m).1
  rcases (show n ≤ -2 ∨ n = 2 ∨ 4 ≤ n by omega) with h | rfl | h
  · refine (trimmed_le hpos _).trans (le_trans (b := (4 : ℝ)) ?_ ?_)
    · norm_num [tiltedRowCharge, evenMinusOneTiltedEdge, tiltedCoupling,
        show n ≤ 0 by omega, show n-2 ≤ 0 by omega]
    · exact tiltedDiagonal_ge_four_of_off_center le_rfl hnz (by omega) (by omega) (by omega)
  · norm_num [trimmedTiltedRowCharge, evenMinusOneTiltedEdge, tiltedDiagonal]
  · refine (trimmed_le hpos _).trans (le_trans (b := (4 : ℝ)) ?_ ?_)
    · norm_num [tiltedRowCharge, evenMinusOneTiltedEdge, tiltedCoupling,
        show ¬ n ≤ 0 by omega, show ¬ n-2 ≤ 0 by omega]
    · exact tiltedDiagonal_ge_four_of_off_center le_rfl hnz (by omega) (by omega) (by omega)

/-- The 13/4 first pivot and the right-tail budget at conserved label -3. -/
def evenMinusThreeTiltedEdge (n : ℤ) : ℝ :=
  if n ≤ 0 then tiltedCoupling else if n = 2 then 13/4 else tiltedCoupling^2/(27/10)

theorem evenMinusThreeTiltedEdge_bounds (n : ℤ) :
    1/4 ≤ evenMinusThreeTiltedEdge n ∧ evenMinusThreeTiltedEdge n ≤ 9 := by
  unfold evenMinusThreeTiltedEdge
  split_ifs <;> norm_num [tiltedCoupling]

theorem evenMinusThree_row_le (n : ℤ) (hn : n % 2 = 0) (hnz : n ≠ 0) :
    trimmedTiltedRowCharge evenMinusThreeTiltedEdge n ≤ tiltedDiagonal 4 (-3) n := by
  have hpos (m : ℤ) : 0 ≤ evenMinusThreeTiltedEdge m :=
    (by norm_num : (0 : ℝ) ≤ 1/4).trans (evenMinusThreeTiltedEdge_bounds m).1
  rcases (show n ≤ -2 ∨ n = 2 ∨ n = 4 ∨ 6 ≤ n by omega) with h | rfl | rfl | h
  · refine (trimmed_le hpos _).trans (le_trans (b := (4 : ℝ)) ?_ ?_)
    · norm_num [tiltedRowCharge, evenMinusThreeTiltedEdge, tiltedCoupling,
        show n ≤ 0 by omega, show n-2 ≤ 0 by omega]
    · exact tiltedDiagonal_ge_four_of_off_center le_rfl hnz (by omega) (by omega) (by omega)
  · norm_num [trimmedTiltedRowCharge, evenMinusThreeTiltedEdge, tiltedDiagonal]
  · norm_num [trimmedTiltedRowCharge, evenMinusThreeTiltedEdge, tiltedDiagonal, tiltedCoupling]
  · refine (trimmed_le hpos _).trans (le_trans ?_ (evenMinusThree_positiveTail n h))
    norm_num [tiltedRowCharge, evenMinusThreeTiltedEdge, tiltedCoupling,
      show ¬ n ≤ 0 by omega, show n ≠ 2 by omega, show ¬ n-2 ≤ 0 by omega, show n-2 ≠ 2 by omega]

end PeriodicAcoustic.Class51
