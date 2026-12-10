import PeriodicAcoustic.Class62HorizontalForce
import PeriodicAcoustic.Class62SecondCenterVertical
import PeriodicAcoustic.Class65HighCrossingPairing
import PeriodicAcoustic.Class62SharpenedRounding

/-! The exact kernel commutator and the two Class 62 edge costs, at the
physical horizontal Fourier rows. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65

def horizontalSecondCenterPairing (f : CellL2) (n r : ℤ) : ℂ :=
  inner ℂ (secondCenterShiftCoefficient n • horizontalFourierRow f (n-2) (r-1))
    (horizontalFourierRow f n r)

theorem verticalDifference_ne_zero (r : ℤ) : (2*(r : ℝ)-1) ≠ 0 := by
  exact_mod_cast (show (2*r-1 : ℤ) ≠ 0 by omega)

theorem horizontalSecondCenterPairing_eq_force {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) :
    let f := formGraphValue 0 u
    let x := secondCenterShiftCoefficient n / ((2*(r : ℝ)-1 : ℝ) : ℂ)
    horizontalSecondCenterPairing f n r =
      inner ℂ (x • DetuningRegime.pointSeven.horizontalForce f (n-2) (r-1))
        (horizontalFourierRow f n r) -
      inner ℂ (x • horizontalFourierRow f (n-2) (r-1))
        (DetuningRegime.pointSeven.horizontalForce f n r) := by
  dsimp only
  let f := formGraphValue 0 u
  let d : ℂ := ((2*(r : ℝ)-1 : ℝ) : ℂ)
  let x := secondCenterShiftCoefficient n / d
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (verticalDifference_ne_zero r)
  have hx : d*x = secondCenterShiftCoefficient n := by
    dsimp only [x]
    field_simp
  have h := horizontal_freeDifference_pairing β e r x
    (horizontalFourierRow f (n-2) (r-1)) (horizontalFourierRow f n r)
    (DetuningRegime.pointSeven.horizontalForce f (n-2) (r-1))
    (DetuningRegime.pointSeven.horizontalForce f n r)
    (horizontalRowEquation_of_kernel β e u hu (n-2) (r-1))
    (horizontalRowEquation_of_kernel β e u hu n r)
  change inner ℂ ((d*x) • horizontalFourierRow f (n-2) (r-1))
    (horizontalFourierRow f n r) = _ at h
  simpa only [hx, horizontalSecondCenterPairing] using h

theorem abs_horizontalSecondCenterPairing_le_low {e A B β : ℝ}
    (hβ : HorizontalSquaresAvoid e A B β) (u : formGraph 0)
    (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ)
    (hd : 0 < min (B+(r : ℝ)^2) (A-(r : ℝ)^2))
    (hd' : 0 < min (B+((r-1 : ℤ) : ℝ)^2) (A-((r-1 : ℤ) : ℝ)^2)) :
    let f := formGraphValue 0 u
    |(horizontalSecondCenterPairing f n r).re| ≤
      ‖secondCenterShiftCoefficient n‖ *
        (horizontalForceBound f (n-2) (r-1) / min (B+((r-1 : ℤ) : ℝ)^2) (A-((r-1 : ℤ) : ℝ)^2)) *
        (horizontalForceBound f n r / min (B+(r : ℝ)^2) (A-(r : ℝ)^2)) := by
  dsimp only
  let f := formGraphValue 0 u
  have hU := horizontalRow_norm_le_bound_div_gap hβ u hu (n-2) (r-1) hd'
  have hV := horizontalRow_norm_le_bound_div_gap hβ u hu n r hd
  refine (Complex.abs_re_le_norm (horizontalSecondCenterPairing f n r)).trans ?_
  unfold horizontalSecondCenterPairing
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hU (norm_nonneg _)) hV (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (div_nonneg (horizontalForceBound_nonneg _ _ _) hd'.le))

theorem abs_horizontalSecondCenterPairing_le_exterior {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) (n r : ℤ) :
    let f := formGraphValue 0 u
    |(horizontalSecondCenterPairing f n r).re| ≤
      (‖secondCenterShiftCoefficient n‖ / |2*(r : ℝ)-1|) *
        (horizontalForceBound f (n-2) (r-1) * ‖horizontalFourierRow f n r‖ +
          ‖horizontalFourierRow f (n-2) (r-1)‖ * horizontalForceBound f n r) := by
  dsimp only
  let f := formGraphValue 0 u
  let x := secondCenterShiftCoefficient n / ((2*(r : ℝ)-1 : ℝ) : ℂ)
  let U := horizontalFourierRow f (n-2) (r-1)
  let V := horizontalFourierRow f n r
  let F := DetuningRegime.pointSeven.horizontalForce f (n-2) (r-1)
  let G := DetuningRegime.pointSeven.horizontalForce f n r
  have hEq : horizontalSecondCenterPairing f n r = inner ℂ (x • F) V - inner ℂ (x • U) G :=
    horizontalSecondCenterPairing_eq_force u hu n r
  have hx : ‖x‖ = ‖secondCenterShiftCoefficient n‖ / |2*(r : ℝ)-1| := by
    simp only [x, norm_div, Complex.norm_real, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [hEq]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)).trans ?_
  rw [norm_smul, norm_smul, ← hx]
  have hF := mul_le_mul_of_nonneg_right (horizontalForce_norm_le_bound f (n-2) (r-1)) (norm_nonneg V)
  have hG := mul_le_mul_of_nonneg_left (horizontalForce_norm_le_bound f n r) (norm_nonneg U)
  rw [mul_assoc, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hF hG) (norm_nonneg x)

theorem norm_secondCenterShiftCoefficient_eq_grid (n : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    ‖secondCenterShiftCoefficient n‖ = (centerCrossingMilli n : ℝ)/1000 := by
  have h : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    norm_num [secondCenterShiftCoefficient_norm, centerCrossingMilli]

theorem sharpenedCrossingEntry_toComplex_exact (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    GaussianRat.toComplex (sharpenedCrossingEntry n r) =
      secondCenterShiftCoefficient n / ((2*(r : ℝ)-1 : ℝ) : ℂ) := by
  have h : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  have hd : (2*(r : ℝ)-1) ≠ 0 := verticalDifference_ne_zero r
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hd)).mpr
  rcases h with rfl | rfl | rfl | rfl <;> apply Complex.ext <;>
    norm_num [sharpenedCrossingEntry, secondCenterShiftCoefficient, GaussianRat.toComplex_eq,
      Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    field_simp [hd]

end PeriodicAcoustic.Class62

