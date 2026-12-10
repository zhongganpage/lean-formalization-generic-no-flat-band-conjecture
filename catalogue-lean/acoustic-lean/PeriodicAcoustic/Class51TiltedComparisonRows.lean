import PeriodicAcoustic.Class51TiltedExceptionalRows

/-! The full collection of Class 51 tilted row certificates, including the
one-dimensional correction at the odd zero conserved label. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class50

private def reflectedEdge (edge : ℤ → ℝ) (n : ℤ) : ℝ :=
  tiltedCoupling^2/edge (-n-2)

private theorem reflectedEdge_bounds {edge : ℤ → ℝ}
    (h : ∀ n, 1/4 ≤ edge n ∧ edge n ≤ 9) (n : ℤ) :
    1/4 ≤ reflectedEdge edge n ∧ reflectedEdge edge n ≤ 16 := by
  have hn := h (-n-2)
  have hpos : 0 < edge (-n-2) := (by norm_num : (0 : ℝ) < 1/4).trans_le hn.1
  unfold reflectedEdge
  constructor
  · apply (le_div_iff₀ hpos).mpr
    norm_num [tiltedCoupling]
    linarith only [hn.2]
  · apply (div_le_iff₀ hpos).mpr
    norm_num [tiltedCoupling]
    linarith only [hn.1]

private theorem reflected_outgoing_cost {edge : ℤ → ℝ}
    (h : ∀ n, edge n ≠ 0) (n : ℤ) :
    tiltedCoupling^2/reflectedEdge edge (n-2) = edge (-n) := by
  have hc : tiltedCoupling ≠ 0 := by norm_num [tiltedCoupling]
  unfold reflectedEdge
  rw [show -(n-2)-2 = -n by omega]
  field_simp [hc, h]

private theorem reflected_row {edge : ℤ → ℝ} (h : ∀ n, edge n ≠ 0) (n : ℤ) :
    tiltedRowCharge (reflectedEdge edge) n = tiltedRowCharge edge (-n) := by
  rw [tiltedRowCharge, reflected_outgoing_cost h, tiltedRowCharge, reflectedEdge, add_comm]

private theorem reflected_trimmed_row {edge : ℤ → ℝ} (h : ∀ n, edge n ≠ 0) (n : ℤ) :
    trimmedTiltedRowCharge (reflectedEdge edge) n = trimmedTiltedRowCharge edge (-n) := by
  unfold trimmedTiltedRowCharge
  rw [reflected_outgoing_cost h, reflectedEdge, add_comm]
  simp only [show (-n+2 = 0) ↔ n-2 = 0 by omega, show (-n-2 = 0) ↔ n+2 = 0 by omega]

private theorem diagonal_reflect (L : ℝ) (w n : ℤ) :
    tiltedDiagonal L (-w) (-n) = tiltedDiagonal L w n := by
  simp only [tiltedDiagonal, Int.cast_neg, ← neg_add, even_two, Even.neg_pow]

private theorem edge_ne_zero {edge : ℤ → ℝ} (h : ∀ n, 1/4 ≤ edge n ∧ edge n ≤ 9)
    (n : ℤ) : edge n ≠ 0 := ((by norm_num : (0 : ℝ) < 1/4).trans_le (h n).1).ne'

/-- The combined odd allocation for all nonzero conserved labels. -/
def oddNonzeroTiltedEdge (w : ℤ) : ℤ → ℝ :=
  if w = -2 then oddMinusTwoTiltedEdge
  else if w = 2 then reflectedEdge oddMinusTwoTiltedEdge
  else farTiltedEdge w

theorem oddNonzeroTiltedEdge_bounds (w n : ℤ) :
    1/4 ≤ oddNonzeroTiltedEdge w n ∧ oddNonzeroTiltedEdge w n ≤ 16 := by
  unfold oddNonzeroTiltedEdge
  split_ifs
  · exact ⟨(oddMinusTwoTiltedEdge_bounds n).1, (oddMinusTwoTiltedEdge_bounds n).2.trans (by norm_num)⟩
  · exact reflectedEdge_bounds oddMinusTwoTiltedEdge_bounds n
  · exact ⟨(farTiltedEdge_bounds w n).1, (farTiltedEdge_bounds w n).2.trans (by norm_num)⟩

theorem oddNonzero_row_le (w n : ℤ) (hw : w % 2 = 0) (hwz : w ≠ 0) (hn : n % 2 = 1) :
    tiltedRowCharge (oddNonzeroTiltedEdge w) n ≤ tiltedDiagonal (76/25) w n := by
  by_cases hm : w = -2
  · subst w
    simpa [oddNonzeroTiltedEdge] using oddMinusTwo_row_le n hn
  by_cases hp : w = 2
  · subst w
    rw [oddNonzeroTiltedEdge, ite_eq_right (by decide : (2 : ℤ) ≠ -2), ite_eq_left rfl,
      reflected_row (edge_ne_zero oddMinusTwoTiltedEdge_bounds)]
    have h := oddMinusTwo_row_le (-n) (by omega)
    simpa [diagonal_reflect (76/25) 2 n] using h
  rw [oddNonzeroTiltedEdge, ite_eq_right hm, ite_eq_right hp]
  exact oddFar_row_le hw (by omega) hn

/-- The combined even allocation for all conserved labels. -/
def evenComparisonTiltedEdge (w : ℤ) : ℤ → ℝ :=
  if w = -1 then evenMinusOneTiltedEdge
  else if w = 1 then reflectedEdge evenMinusOneTiltedEdge
  else if w = -3 then evenMinusThreeTiltedEdge
  else if w = 3 then reflectedEdge evenMinusThreeTiltedEdge
  else farTiltedEdge w

theorem evenComparisonTiltedEdge_bounds (w n : ℤ) :
    1/4 ≤ evenComparisonTiltedEdge w n ∧ evenComparisonTiltedEdge w n ≤ 16 := by
  unfold evenComparisonTiltedEdge
  split_ifs
  · exact ⟨(evenMinusOneTiltedEdge_bounds n).1, (evenMinusOneTiltedEdge_bounds n).2.trans (by norm_num)⟩
  · exact reflectedEdge_bounds evenMinusOneTiltedEdge_bounds n
  · exact ⟨(evenMinusThreeTiltedEdge_bounds n).1, (evenMinusThreeTiltedEdge_bounds n).2.trans (by norm_num)⟩
  · exact reflectedEdge_bounds evenMinusThreeTiltedEdge_bounds n
  · exact ⟨(farTiltedEdge_bounds w n).1, (farTiltedEdge_bounds w n).2.trans (by norm_num)⟩

theorem evenComparison_row_le (w n : ℤ) (hw : w % 2 = 1) (hn : n % 2 = 0) (hnz : n ≠ 0) :
    trimmedTiltedRowCharge (evenComparisonTiltedEdge w) n ≤ tiltedDiagonal 4 w n := by
  by_cases hm1 : w = -1
  · subst w
    simpa [evenComparisonTiltedEdge] using evenMinusOne_row_le n hn hnz
  by_cases hp1 : w = 1
  · subst w
    simp only [evenComparisonTiltedEdge, hm1, ite_false, ite_true]
    rw [reflected_trimmed_row (edge_ne_zero evenMinusOneTiltedEdge_bounds)]
    have h := evenMinusOne_row_le (-n) (by omega) (by omega)
    simpa [diagonal_reflect 4 1 n] using h
  by_cases hm3 : w = -3
  · subst w
    simpa [evenComparisonTiltedEdge] using evenMinusThree_row_le n hn hnz
  by_cases hp3 : w = 3
  · subst w
    simp only [evenComparisonTiltedEdge, hm1, hp1, hm3, ite_false, ite_true]
    rw [reflected_trimmed_row (edge_ne_zero evenMinusThreeTiltedEdge_bounds)]
    have h := evenMinusThree_row_le (-n) (by omega) (by omega)
    simpa [diagonal_reflect 4 3 n] using h
  rw [evenComparisonTiltedEdge, ite_eq_right hm1, ite_eq_right hp1, ite_eq_right hm3, ite_eq_right hp3]
  apply le_trans _ (evenFar_row_le hw (by omega) hn hnz)
  have hpos (m : ℤ) : 0 ≤ farTiltedEdge w m :=
    (by norm_num : (0 : ℝ) ≤ 1/4).trans (farTiltedEdge_bounds w m).1
  unfold trimmedTiltedRowCharge tiltedRowCharge
  exact add_le_add (by split <;> simp [hpos]) (by split <;> simp [div_nonneg (sq_nonneg _) (hpos _)])

/-- Half-line allocation separating the two sides of the central odd bond. -/
def oddZeroTiltedEdge (n : ℤ) : ℝ :=
  if n < 0 then tiltedCoupling^2/(6/5) else 6/5

theorem oddZeroTiltedEdge_bounds (n : ℤ) :
    1/4 ≤ oddZeroTiltedEdge n ∧ oddZeroTiltedEdge n ≤ 16 := by
  unfold oddZeroTiltedEdge
  split_ifs <;> norm_num [tiltedCoupling]

/-- Compensation by the squared difference across the central odd bond
replaces that bond by the same positive diagonal charge at both endpoints. -/
theorem oddZero_bond_compensation (a b : ℂ) :
    (2*tiltedCoupling)*(conj a*b).re+tiltedCoupling*‖a-b‖^2 =
      tiltedCoupling*‖a‖^2+tiltedCoupling*‖b‖^2 := by
  have hi : inner ℂ a b = conj a*b := by simp [RCLike.inner_apply, mul_comm]
  rw [norm_sub_sq (𝕜 := ℂ), hi, RCLike.re_eq_complex_re]
  ring

/-- After the central bond is converted to diagonal terms, every odd row
at zero conserved label has strictly positive residual at level 4. -/
theorem oddZero_compensated_row_strict (n : ℤ) (hn : n % 2 = 1) :
    (if n = -1 then 0 else oddZeroTiltedEdge n) +
      (if n = 1 then 0 else tiltedCoupling^2/oddZeroTiltedEdge (n-2)) <
        tiltedDiagonal 4 0 n+(if n = -1 ∨ n = 1 then tiltedCoupling else 0) := by
  rcases (show n ≤ -3 ∨ n = -1 ∨ n = 1 ∨ 3 ≤ n by omega) with h | rfl | rfl | h
  · simp only [show n ≠ -1 by omega, show n ≠ 1 by omega, ite_false, or_self, add_zero,
      oddZeroTiltedEdge, show n < 0 by omega, show n-2 < 0 by omega, ite_true]
    exact (show tiltedCoupling^2/(6/5)+tiltedCoupling^2/(tiltedCoupling^2/(6/5)) < (41/9 : ℝ) by
      norm_num [tiltedCoupling]).trans_le (oddZero_tailDiagonal n (Or.inl h))
  · norm_num [oddZeroTiltedEdge, tiltedDiagonal, tiltedCoupling]
  · norm_num [oddZeroTiltedEdge, tiltedDiagonal, tiltedCoupling]
  · simp only [show n ≠ -1 by omega, show n ≠ 1 by omega, ite_false, or_self, add_zero,
      oddZeroTiltedEdge, show ¬ n < 0 by omega, show ¬ n-2 < 0 by omega]
    exact oddZero_tail_cost.1.trans_le (oddZero_tailDiagonal n (Or.inr h))

end PeriodicAcoustic.Class51
