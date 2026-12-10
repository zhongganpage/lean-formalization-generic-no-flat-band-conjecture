import PeriodicAcoustic.Class50TiltedReference

/-! Rowwise Young certificates for both parities of the Class 50 tilted
Jacobi form. Each edge charges its lower endpoint a positive weight and
its upper endpoint the reciprocal weight times the squared coupling. -/

noncomputable section

namespace PeriodicAcoustic.Class50

def tiltedCoupling : ℝ := 49 / 25

def tiltedRowCharge (edge : ℤ → ℝ) (n : ℤ) : ℝ :=
  edge n + tiltedCoupling ^ 2 / edge (n - 2)

private def twoCenterEdge (p : ℤ) (left right mid : ℝ) (n : ℤ) : ℝ :=
  if n < p then tiltedCoupling ^ 2 / left else if n = p then mid else right

private theorem twoCenterRow_left {p n : ℤ} (hn : n < p) (left : ℝ)
    (right mid : ℝ) :
    tiltedRowCharge (twoCenterEdge p left right mid) n = tiltedCoupling ^ 2 / left + left := by
  simp [tiltedRowCharge, twoCenterEdge, hn, show n - 2 < p by omega]
  norm_num [tiltedCoupling]

private theorem twoCenterRow_first (p : ℤ) (left right mid : ℝ) :
    tiltedRowCharge (twoCenterEdge p left right mid) p = mid + left := by
  simp [tiltedRowCharge, twoCenterEdge, show p - 2 < p by omega]
  norm_num [tiltedCoupling]

private theorem twoCenterRow_second (p : ℤ) (left right mid : ℝ) :
    tiltedRowCharge (twoCenterEdge p left right mid) (p + 2) =
      right + tiltedCoupling ^ 2 / mid := by
  simp [tiltedRowCharge, twoCenterEdge, show ¬(p + 2 < p) by omega,
    show p + 2 ≠ p by omega]

private theorem twoCenterRow_right {p n : ℤ} (hn : p + 2 < n) (left right mid : ℝ) :
    tiltedRowCharge (twoCenterEdge p left right mid) n = right + tiltedCoupling ^ 2 / right := by
  simp [tiltedRowCharge, twoCenterEdge, show ¬(n < p) by omega, show n ≠ p by omega,
    show ¬(n - 2 < p) by omega, show n - 2 ≠ p by omega]

private theorem int_sq_ge {k n : ℤ} (hk : 0 ≤ k) (hn : k ≤ n ∨ n ≤ -k) :
    (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
  rcases hn with hp | hn
  · have h : (k : ℝ) ≤ n := by exact_mod_cast hp
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) - k by linarith)
      (show 0 ≤ (n : ℝ) + k by linarith)]
  · have h : (n : ℝ) ≤ -(k : ℝ) := by exact_mod_cast hn
    nlinarith only [mul_nonneg (show 0 ≤ -(n : ℝ) - k by linarith)
      (show 0 ≤ -(n : ℝ) + k by linarith)]

private theorem le_tiltedDiagonal {L a : ℝ} {w n : ℤ} (hn : n ≠ 0)
    (h : (a - 4) * (n : ℝ) ^ 2 ≤ ((n : ℝ) + (w : ℝ)) ^ 2 - L) :
    a ≤ tiltedDiagonal L w n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp := (le_div_iff₀ (sq_pos_of_ne_zero hnR)).mpr h
  unfold tiltedDiagonal
  linarith only [hp]

private theorem nondefect_odd_ge (w n : ℤ) (hw : w % 2 = 0) (hn : n % 2 = 1)
    (h₁ : n ≠ -w - 1) (h₂ : n ≠ -w + 1) : 4 ≤ tiltedDiagonal (81 / 40) w n := by
  have hs := int_sq_ge (k := 3) (n := n + w) (by norm_num) (by omega)
  push_cast at hs
  apply le_tiltedDiagonal (by omega)
  linarith only [hs]

private theorem nondefect_even_ge (w n : ℤ) (hw : w % 2 = 1) (hn : n % 2 = 0)
    (hnz : n ≠ 0) (h₁ : n ≠ -w - 1) (h₂ : n ≠ -w + 1) : 4 ≤ tiltedDiagonal (7 / 2) w n := by
  have hs := int_sq_ge (k := 3) (n := n + w) (by norm_num) (by omega)
  push_cast at hs
  apply le_tiltedDiagonal hnz
  linarith only [hs]

private theorem defect_square (w n : ℤ) (h : n = -w - 1 ∨ n = -w + 1) :
    ((n : ℝ) + (w : ℝ)) ^ 2 = 1 := by
  rw [← Int.cast_add]
  rcases h with h | h
  · norm_num [show n + w = -1 by omega]
  · norm_num [show n + w = 1 by omega]

private theorem large_odd_defect_ge (w n : ℤ) (hw : w ≤ -4 ∨ 4 ≤ w)
    (hn : n = -w - 1 ∨ n = -w + 1) : 97 / 25 ≤ tiltedDiagonal (81 / 40) w n := by
  have hs := int_sq_ge (k := 3) (n := n) (by norm_num) (by omega)
  have hp := defect_square w n hn
  apply le_tiltedDiagonal (by omega)
  norm_num at hs
  linarith only [hs, hp]

private theorem even_defect_ge (w n : ℤ) (hn : n % 2 = 0) (hnz : n ≠ 0)
    (hloc : n = -w - 1 ∨ n = -w + 1) : 27 / 8 ≤ tiltedDiagonal (7 / 2) w n := by
  have hs := int_sq_ge (k := 2) (n := n) (by norm_num) (by omega)
  have hp := defect_square w n hloc
  apply le_tiltedDiagonal hnz
  norm_num at hs
  linarith only [hs, hp]

private theorem even_strong_defect_ge (w n : ℤ) (hn : n % 2 = 0) (hnz : n ≠ 0)
    (hloc : n = -w - 1 ∨ n = -w + 1) (h₂ : ¬(n = 2 ∨ n = -2)) :
    123 / 32 ≤ tiltedDiagonal (7 / 2) w n := by
  have hs := int_sq_ge (k := 4) (n := n) (by norm_num) (by omega)
  have hp := defect_square w n hloc
  apply le_tiltedDiagonal hnz
  norm_num at hs
  linarith only [hs, hp]

private def oddZeroEdge (n : ℤ) : ℝ :=
  if n < -3 then tiltedCoupling ^ 2 / (49 / 50) else
  if n = -3 then tiltedCoupling ^ 2 / (507 / 500) else
  if n = -1 then tiltedCoupling else
  if n = 1 then 507 / 500 else 49 / 50

private def oddMinusTwoEdge : ℤ → ℝ := twoCenterEdge 1 1 (7 / 5) tiltedCoupling

private def reflectEdge (edge : ℤ → ℝ) (n : ℤ) : ℝ :=
  tiltedCoupling ^ 2 / edge (-n - 2)

/-- Young weights on the odd chain, with reflected weights at w = 2. -/
def oddTiltedEdge (w : ℤ) : ℤ → ℝ :=
  if w = 0 then oddZeroEdge else
  if w = -2 then oddMinusTwoEdge else
  if w = 2 then reflectEdge oddMinusTwoEdge else
    twoCenterEdge (-w - 1) (161 / 100) (161 / 100) tiltedCoupling

private def evenMiddleWeight (w : ℤ) : ℝ :=
  if -w - 1 = 2 ∨ -w - 1 = -2 then 7 / 4 else
  if -w + 1 = 2 ∨ -w + 1 = -2 then tiltedCoupling ^ 2 / (7 / 4) else
    tiltedCoupling

/-- Young weights on the even chain. The central bond allocates its
smaller charge to the possible defect at |n| = 2. -/
def evenTiltedEdge (w : ℤ) : ℤ → ℝ :=
  twoCenterEdge (-w - 1) (161 / 100) (161 / 100) (evenMiddleWeight w)

theorem oddTiltedEdge_bounds (w n : ℤ) : 1 / 4 ≤ oddTiltedEdge w n ∧ oddTiltedEdge w n ≤ 4 := by
  unfold oddTiltedEdge
  split_ifs <;> simp only [reflectEdge, oddZeroEdge, oddMinusTwoEdge, twoCenterEdge] <;>
    split_ifs <;> norm_num [tiltedCoupling]

theorem evenTiltedEdge_bounds (w n : ℤ) : 1 / 4 ≤ evenTiltedEdge w n ∧ evenTiltedEdge w n ≤ 4 := by
  unfold evenTiltedEdge twoCenterEdge evenMiddleWeight
  split_ifs <;> norm_num [tiltedCoupling]

private theorem oddZeroRow_le (n : ℤ) (hn : n % 2 = 1) :
    tiltedRowCharge oddZeroEdge n ≤ tiltedDiagonal (81 / 40) 0 n := by
  by_cases hlocal : -3 ≤ n ∧ n ≤ 3
  · have hcases : n = -3 ∨ n = -1 ∨ n = 1 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;>
      norm_num [tiltedRowCharge, oddZeroEdge, tiltedDiagonal, tiltedCoupling]
  have hfar := int_sq_ge (k := 5) (n := n) (by norm_num) (by omega)
  have hdiag : 4919 / 1000 ≤ tiltedDiagonal (81 / 40) 0 n := by
    apply le_tiltedDiagonal (by omega)
    norm_num at hfar ⊢
    linarith only [hfar]
  refine le_trans ?_ hdiag
  rcases (show n ≤ -5 ∨ 5 ≤ n by omega) with ha | hb
  · norm_num [tiltedRowCharge, oddZeroEdge, tiltedCoupling,
      show n < -3 by omega, show n - 2 < -3 by omega]
  · norm_num [tiltedRowCharge, oddZeroEdge, tiltedCoupling,
      show ¬ n < -3 by omega, show n ≠ -3 by omega, show n ≠ -1 by omega, show n ≠ 1 by omega,
      show ¬ n - 2 < -3 by omega, show n - 2 ≠ -3 by omega, show n - 2 ≠ -1 by omega,
      show n - 2 ≠ 1 by omega]

private theorem oddMinusTwoRow_le (n : ℤ) (hn : n % 2 = 1) :
    tiltedRowCharge oddMinusTwoEdge n ≤ tiltedDiagonal (81 / 40) (-2) n := by
  rcases (show n ≤ -1 ∨ n = 1 ∨ n = 3 ∨ 5 ≤ n by omega) with h | rfl | rfl | h
  · have hnR : (n : ℝ) ≤ -1 := by exact_mod_cast h
    have hdiag : 5 ≤ tiltedDiagonal (81 / 40) (-2) n := by
      apply le_tiltedDiagonal (by omega)
      push_cast
      nlinarith only [hnR]
    rw [oddMinusTwoEdge, twoCenterRow_left (show n < 1 by omega)]
    exact le_trans (by norm_num [tiltedCoupling]) hdiag
  · norm_num [oddMinusTwoEdge, tiltedRowCharge, twoCenterEdge, tiltedCoupling, tiltedDiagonal]
  · norm_num [oddMinusTwoEdge, tiltedRowCharge, twoCenterEdge, tiltedCoupling, tiltedDiagonal]
  · have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have hdiag : 4279 / 1000 ≤ tiltedDiagonal (81 / 40) (-2) n := by
      apply le_tiltedDiagonal (by omega)
      push_cast
      nlinarith only [hnR, sq_nonneg ((n : ℝ) - 5)]
    rw [oddMinusTwoEdge, twoCenterRow_right (show (1 : ℤ) + 2 < n by omega)]
    exact le_trans (by norm_num [tiltedCoupling]) hdiag

private theorem reflectRow_eq (edge : ℤ → ℝ) (hnz : ∀ n, edge n ≠ 0) (n : ℤ) :
    tiltedRowCharge (reflectEdge edge) n = tiltedRowCharge edge (-n) := by
  unfold tiltedRowCharge reflectEdge
  rw [show -(n - 2) - 2 = -n by omega, show -n - 2 = (-n) - 2 by rfl]
  have hc : tiltedCoupling ≠ 0 := by norm_num [tiltedCoupling]
  field_simp [hc, hnz]
  ring

private theorem tiltedDiagonal_neg_neg (L : ℝ) (w n : ℤ) :
    tiltedDiagonal L (-w) (-n) = tiltedDiagonal L w n := by
  simp only [tiltedDiagonal, Int.cast_neg, ← neg_add, even_two, Even.neg_pow]

/-- Every odd row pays both tilted edge costs at level 81/40. -/
theorem oddTiltedRow_le (w n : ℤ) (hw : w % 2 = 0) (hn : n % 2 = 1) :
    tiltedRowCharge (oddTiltedEdge w) n ≤ tiltedDiagonal (81 / 40) w n := by
  by_cases hzero : w = 0
  · subst w
    simpa [oddTiltedEdge] using oddZeroRow_le n hn
  by_cases hneg : w = -2
  · subst w
    simpa [oddTiltedEdge] using oddMinusTwoRow_le n hn
  by_cases hpos : w = 2
  · subst w
    have hnonzero (k : ℤ) : oddMinusTwoEdge k ≠ 0 := by
      unfold oddMinusTwoEdge twoCenterEdge
      split_ifs <;> norm_num [tiltedCoupling]
    have hreflect := oddMinusTwoRow_le (-n) (by omega)
    rw [← reflectRow_eq oddMinusTwoEdge hnonzero n] at hreflect
    have hdiag := tiltedDiagonal_neg_neg (81 / 40) 2 n
    norm_num at hdiag
    simpa [oddTiltedEdge, hdiag] using hreflect
  let p := -w - 1
  have het : oddTiltedEdge w = twoCenterEdge p (161 / 100) (161 / 100) tiltedCoupling := by
    simp [oddTiltedEdge, p, hzero, hneg, hpos]
  have hwfar : w ≤ -4 ∨ 4 ≤ w := by omega
  rcases (show n < p ∨ n = p ∨ n = p + 2 ∨ p + 2 < n by dsimp [p]; omega) with
    h | rfl | rfl | h
  · rw [het, twoCenterRow_left h]
    exact le_trans (by norm_num [tiltedCoupling]) (nondefect_odd_ge w n hw hn
      (by dsimp [p] at h; omega) (by dsimp [p] at h; omega))
  · rw [het, twoCenterRow_first]
    exact le_trans (by norm_num [tiltedCoupling])
      (large_odd_defect_ge w p hwfar (Or.inl rfl))
  · rw [het, twoCenterRow_second]
    exact le_trans (by norm_num [tiltedCoupling])
      (large_odd_defect_ge w (p + 2) hwfar (Or.inr (by dsimp [p]; omega)))
  · rw [het, twoCenterRow_right h]
    exact le_trans (by norm_num [tiltedCoupling]) (nondefect_odd_ge w n hw hn
      (by dsimp [p] at h; omega) (by dsimp [p] at h; omega))

/-- Every nonzero even row pays both tilted edge costs at level 7/2.
The omitted zero row carries no diagonal or coupling contribution. -/
theorem evenTiltedRow_le (w n : ℤ) (hw : w % 2 = 1) (hn : n % 2 = 0) (hnz : n ≠ 0) :
    tiltedRowCharge (evenTiltedEdge w) n ≤ tiltedDiagonal (7 / 2) w n := by
  let p := -w - 1
  have het : evenTiltedEdge w = twoCenterEdge p (161 / 100) (161 / 100) (evenMiddleWeight w) := rfl
  rcases (show n < p ∨ n = p ∨ n = p + 2 ∨ p + 2 < n by dsimp [p]; omega) with
    h | rfl | rfl | h
  · rw [het, twoCenterRow_left h]
    exact le_trans (by norm_num [tiltedCoupling]) (nondefect_even_ge w n hw hn hnz
      (by dsimp [p] at h; omega) (by dsimp [p] at h; omega))
  · rw [het, twoCenterRow_first]
    by_cases hfirst : p = 2 ∨ p = -2
    · exact le_trans (by norm_num [evenMiddleWeight, ← show p = -w - 1 by rfl, hfirst])
        (even_defect_ge w p hn hnz (Or.inl rfl))
    have hdiag := even_strong_defect_ge w p hn hnz (Or.inl rfl) hfirst
    refine le_trans ?_ hdiag
    simp only [evenMiddleWeight, ← show p = -w - 1 by rfl, ite_eq_right hfirst]
    split_ifs <;> norm_num [tiltedCoupling]
  · rw [het, twoCenterRow_second]
    have hloc : p + 2 = -w + 1 := by dsimp [p]; omega
    by_cases hsecond : p + 2 = 2 ∨ p + 2 = -2
    · have hfirst : ¬(p = 2 ∨ p = -2) := by omega
      have hmid : evenMiddleWeight w = tiltedCoupling ^ 2 / (7 / 4) := by
        unfold evenMiddleWeight
        rw [ite_eq_right hfirst, ite_eq_left (show -w + 1 = 2 ∨ -w + 1 = -2 by rwa [← hloc])]
      rw [hmid]
      exact le_trans (by norm_num [tiltedCoupling])
        (even_defect_ge w (p + 2) hn hnz (Or.inr hloc))
    have hdiag := even_strong_defect_ge w (p + 2) hn hnz (Or.inr hloc) hsecond
    refine le_trans ?_ hdiag
    simp only [evenMiddleWeight, ← hloc, ite_eq_right hsecond]
    split_ifs <;> norm_num [tiltedCoupling]
  · rw [het, twoCenterRow_right h]
    exact le_trans (by norm_num [tiltedCoupling]) (nondefect_even_ge w n hw hn hnz
      (by dsimp [p] at h; omega) (by dsimp [p] at h; omega))

end PeriodicAcoustic.Class50
