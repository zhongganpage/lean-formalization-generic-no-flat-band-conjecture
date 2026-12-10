import PeriodicAcoustic.Class49VerticalRows
import PeriodicAcoustic.Class65HorizontalKernel

/-! Exact opposite-sign crossing and its divided high-vertical
commutator entry in the physical Class 65 normalization. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class49.AnalyticStrip

theorem theta_pos (p : DetuningRegime) : 0 < (p.theta : ℝ) := by
  cases p <;> norm_num [theta]

theorem removedCrossing_cast (p : DetuningRegime) :
    (p.removedCrossing : ℝ) = Class49.VerticalRows.crossing p.theta := by
  norm_num [removedCrossing, Class49.VerticalRows.crossing]

private theorem axialEntry_cross_forward (p : DetuningRegime) (n m r : ℤ) :
    p.normalizedAxialEntry (Class49.g n m r) (Class49.g (n-2) m (r-1)) =
      Class49.VerticalRows.edge p.theta n (-Class49.g 2 0 1) := by
  have h : Class49.g n m r - Class49.g (n-2) m (r-1) = Class49.g 2 0 1 := by
    funext j
    fin_cases j <;> simp [Class49.g, Pi.sub_apply, Matrix.cons_val_two]
  rw [normalizedAxialEntry, h]
  simp [normalizedAxialMomentum, Class49.VerticalRows.edge, Class49.VerticalRows.p, Class49.g,
    sub_eq_add_neg, mul_comm Complex.I]

private theorem axialEntry_cross_reverse (p : DetuningRegime) (n m r : ℤ) :
    p.normalizedAxialEntry (Class49.g (n-2) m (r-1)) (Class49.g n m r) =
      Class49.VerticalRows.edge p.theta (n-2) (Class49.g 2 0 1) := by
  have h : Class49.g (n-2) m (r-1) - Class49.g n m r = -Class49.g 2 0 1 := by
    funext j
    fin_cases j <;> simp [Class49.g, Pi.sub_apply, Matrix.cons_val_two]
  rw [normalizedAxialEntry, h]
  simp [normalizedAxialMomentum, Class49.VerticalRows.edge, Class49.VerticalRows.p, Class49.g,
    mul_comm Complex.I]

/-- The divided signed coefficient between the two literal opposite-sign
center labels has the phase and magnitude used by the sparse certificate. -/
theorem dividedOppositeCrossing (p : DetuningRegime) (n m r : ℤ) (hn : n = 0 ∨ n = 1) :
    (p.normalizedAxialEntry (Class49.g n m r) (Class49.g (n-2) m (r-1)) +
      conj (p.normalizedAxialEntry (Class49.g (n-2) m (r-1)) (Class49.g n m r))) /
      (2*Complex.I*((p.theta : ℝ) : ℂ)) = Complex.I*((p.removedCrossing : ℝ) : ℂ) := by
  rw [axialEntry_cross_forward, axialEntry_cross_reverse, p.removedCrossing_cast]
  exact Class49.VerticalRows.signed_crossing p.theta p.theta_pos.ne' n hn

theorem crossingEntry_toComplex (p : DetuningRegime) (r : ℤ) :
    GaussianRat.toComplex (p.crossingEntry r) =
      Complex.I * (((p.removedCrossing/(2*(r : ℚ)-1) : ℚ) : ℝ) : ℂ) := by
  rw [GaussianRat.toComplex_eq]
  apply Complex.ext <;>
    simp only [crossingEntry, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Rat.cast_zero, mul_zero, zero_mul, one_mul, sub_zero,
      zero_add]

theorem horizontalSymbol_verticalDifference (β e : ℝ) (r m : ℤ) :
    horizontalSymbol β e r m-horizontalSymbol β e (r-1) m = 2*(r : ℝ)-1 := by
  unfold horizontalSymbol
  push_cast
  ring

theorem verticalDifference_ne_zero (r : ℤ) : 2*(r : ℝ)-1 ≠ 0 := by
  have h : (2*r-1 : ℤ) ≠ 0 := by omega
  exact_mod_cast h

/-- Multiplication by the free vertical difference recovers the removed
signed coefficient exactly, at every horizontal label. -/
theorem crossingEntry_freeDifference (p : DetuningRegime) (β e : ℝ) (r m : ℤ) :
    ((horizontalSymbol β e r m-horizontalSymbol β e (r-1) m : ℝ) : ℂ) *
        GaussianRat.toComplex (p.crossingEntry r) =
      Complex.I*((p.removedCrossing : ℝ) : ℂ) := by
  rw [horizontalSymbol_verticalDifference, p.crossingEntry_toComplex]
  push_cast
  have hd : ((2*(r : ℝ)-1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (verticalDifference_ne_zero r)
  push_cast at hd
  field_simp

theorem detunedCrossing_entry (p : DetuningRegime) (β e : ℝ) (n m r : ℤ)
    (hn : n = 0 ∨ n = 1) :
    ((horizontalSymbol β e r m-horizontalSymbol β e (r-1) m : ℝ) : ℂ) *
      (if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0 else
        GaussianRat.toComplex (p.crossingEntry r)) =
      if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0 else
        (p.normalizedAxialEntry (Class49.g n m r) (Class49.g (n-2) m (r-1)) +
          conj (p.normalizedAxialEntry (Class49.g (n-2) m (r-1)) (Class49.g n m r))) /
          (2*Complex.I*((p.theta : ℝ) : ℂ)) := by
  split
  · simp
  · rw [crossingEntry_freeDifference, dividedOppositeCrossing p n m r hn]

end PeriodicAcoustic.Class65.DetuningRegime
