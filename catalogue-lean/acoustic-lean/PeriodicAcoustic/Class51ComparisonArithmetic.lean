import PeriodicAcoustic.Class50TiltedParity

/-! Exact Schur and comparison levels for the isolated Class 51 interval.
The energies here are in units of π². -/

noncomputable section

namespace PeriodicAcoustic.Class51

open Class50

private theorem le_tiltedDiagonal {L a : ℝ} {w n : ℤ} (hn : n ≠ 0)
    (h : (a-4)*(n : ℝ)^2 ≤ ((n : ℝ)+(w : ℝ))^2-L) :
    a ≤ tiltedDiagonal L w n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hb := (le_div_iff₀ (sq_pos_of_ne_zero hnR)).mpr h
  unfold tiltedDiagonal
  linarith only [hb]

/-- First-transverse Schur pivots at the lower comparison level. -/
theorem firstTransverse_schur_pivots :
    (44/5 : ℝ) < 9+47/30-171/100-(47/60)^2/(25-171/100) ∧
      (47/60 : ℝ)^2/(44/5) < 11/150 ∧
      (1 : ℝ)+47/60-171/100 = 11/150 := by
  norm_num

/-- At level 3 the upper ground direction remains positive after the Schur cost. -/
theorem secondFirstTransverse_schur_margin :
    (47/60 : ℝ)^2/6 < 1+3*(47/60)-3 := by
  norm_num

/-- The reflected odd zero-label tail has the same lower diagonal on either side. -/
theorem oddZero_tailDiagonal (n : ℤ) (hn : n ≤ -3 ∨ 3 ≤ n) :
    (41/9 : ℝ) ≤ tiltedDiagonal 4 0 n := by
  have hn2 : (9 : ℝ) ≤ (n : ℝ)^2 := by
    rcases hn with h | h
    · have hR : (n : ℝ) ≤ -3 := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ -(n : ℝ)-3 by linarith)
        (show 0 ≤ -(n : ℝ)+3 by linarith)]
    · have hR : (3 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ)-3 by linarith)
        (show 0 ≤ (n : ℝ)+3 by linarith)]
  apply le_tiltedDiagonal (by omega)
  norm_num
  linarith only [hn2]

theorem oddZero_tail_cost :
    (6/5 : ℝ)+tiltedCoupling^2/(6/5) < 41/9 ∧
      (6/5 : ℝ) < tiltedDiagonal 4 0 1+tiltedCoupling := by
  norm_num [tiltedCoupling, tiltedDiagonal]

/-- The four rows used by the exceptional odd chain at w=-2. -/
theorem oddMinusTwo_rows :
    tiltedDiagonal (76/25) (-2) (-1) = 249/25 ∧
      tiltedDiagonal (76/25) (-2) 1 = 49/25 ∧
      tiltedDiagonal (76/25) (-2) 3 = 283/75 ∧
      tiltedDiagonal (76/25) (-2) 5 = 2649/625 := by
  norm_num [tiltedDiagonal]

theorem oddMinusTwo_leftTail (n : ℤ) (hn : n ≤ -3) :
    (5 : ℝ) ≤ tiltedDiagonal (76/25) (-2) n := by
  have h : (n : ℝ) ≤ -3 := by exact_mod_cast hn
  apply le_tiltedDiagonal (by omega)
  norm_num
  nlinarith only [h]

theorem oddMinusTwo_rightTail (n : ℤ) (hn : 7 ≤ n) :
    (5449/1225 : ℝ) ≤ tiltedDiagonal (76/25) (-2) n := by
  have h : (7 : ℝ) ≤ n := by exact_mod_cast hn
  apply le_tiltedDiagonal (by omega)
  norm_num
  nlinarith only [h, sq_nonneg ((n : ℝ)-7)]

/-- Tail absorption and central determinant inequalities for w=-2. -/
theorem oddMinusTwo_pivot_bounds :
    (1 : ℝ)+tiltedCoupling^2 < 5 ∧
      tiltedCoupling^2/(224/25) < 43/100 ∧
      (653/200 : ℝ)+tiltedCoupling^2/(653/200) < 5449/1225 ∧
      0 < (2649/625 : ℝ)-tiltedCoupling^2/(653/200) ∧
      tiltedCoupling^2/(2649/625-tiltedCoupling^2/(653/200)) < 251/200 ∧
      (49/25 : ℝ)-43/100 = 153/100 ∧
      (283/75 : ℝ)-251/200 = 1511/600 ∧
      tiltedCoupling^2 < (153/100)*(1511/600) := by
  norm_num [tiltedCoupling]

/-- The exceptional even chain at w=-3, with its zero row deleted. -/
theorem evenMinusThree_rows :
    tiltedDiagonal 4 (-3) 2 = 13/4 ∧ tiltedDiagonal 4 (-3) 4 = 61/16 := by
  norm_num [tiltedDiagonal]

theorem evenMinusThree_positiveTail (n : ℤ) (hn : 6 ≤ n) :
    (149/36 : ℝ) ≤ tiltedDiagonal 4 (-3) n := by
  have h : (6 : ℝ) ≤ n := by exact_mod_cast hn
  apply le_tiltedDiagonal (by omega)
  norm_num
  nlinarith only [h, sq_nonneg ((n : ℝ)-6)]

theorem evenMinusThree_pivot_bounds :
    (27/10 : ℝ)+tiltedCoupling^2/(27/10) < 149/36 ∧
      tiltedCoupling^2 < (13/4)*(61/16-tiltedCoupling^2/(27/10)) := by
  norm_num [tiltedCoupling]

/-- The source's six-label trial quotient before comparison with the endpoint. -/
def trialQuotient : ℝ :=
  1+(444/100+(576/10)*(12/100)^2+160*(23/1000)^2-
    (1176/100)*(12/100)-(588/10)*(12/100)*(23/1000))/(1+(12/100)^2+(23/1000)^2)

theorem trialQuotient_lt :
    trialQuotient = 4795521/1014929 ∧ trialQuotient < 473/100 := by
  norm_num [trialQuotient]

/-- The comparison sums required to allow only one low sector. -/
theorem separated_energy_levels :
    (19/4 : ℝ) < 4+1 ∧
      (76/25 : ℝ)+171/100 = 19/4 ∧
      (19/4 : ℝ) < 4+171/100 ∧
      (19/4 : ℝ) < 81/40+3 := by
  norm_num

end PeriodicAcoustic.Class51
