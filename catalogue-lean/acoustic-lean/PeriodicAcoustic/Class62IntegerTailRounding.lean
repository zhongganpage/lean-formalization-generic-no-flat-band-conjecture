import PeriodicAcoustic.Class62IntegerTableChecker

/-! The large-layer row estimate uses the sum of the individually
rounded static contributions, evaluated only at the two boundary rows. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class62

def sharpenedTailSlotRounding (r : ℤ) (a : ℤ × DetuningIntegerComplex) : ℕ :=
  ceilSqrt (roundUpQuotient (100*detuningIntSquare a.2) ((2*(r-a.1)-1).natAbs^2))

private theorem norm_tailSlot_le_rounded_at (r : ℤ) (a : ℤ × DetuningIntegerComplex) :
    ‖detuningIntToComplex a.2 / (10000000*((2*(r-a.1)-1 : ℤ) : ℂ))‖ ≤
      (sharpenedTailSlotRounding r a : ℝ)/100000000 := by
  let d := 2*(r-a.1)-1
  have hd : d ≠ 0 := by dsimp [d]; omega
  let z : GaussianRat := ⟨(a.2.1 : ℚ)/(10000000*(d : ℚ)),(a.2.2 : ℚ)/(10000000*(d : ℚ))⟩
  have hZ : detuningIntToComplex a.2 =
      (10000000*(d : ℂ))*GaussianRat.toComplex z := by
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    apply Complex.ext <;>
      simp only [detuningIntToComplex,GaussianRat.toComplex_eq,z,Rat.cast_div,Rat.cast_mul,
        Rat.cast_ofNat,Rat.cast_intCast,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,
        Complex.im_ofNat,Complex.intCast_re,Complex.intCast_im,mul_zero,zero_mul,add_zero,sub_zero] <;>
      field_simp
  have hdC : ((d : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hd
  have hz : GaussianRat.toComplex z =
      detuningIntToComplex a.2 / (10000000*(d : ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hdC)).mpr
    rw [mul_comm,hZ]
  change ‖detuningIntToComplex a.2 / (10000000*(d : ℂ))‖ ≤ _
  rw [← hz]
  have hEq := roundedIntGaussian_eq a.2 d z 10000000 100 1 hd (by decide)
    (by norm_num) hZ
  rw [one_mul] at hEq
  rw [show sharpenedTailSlotRounding r a = _ from hEq]
  exact sharpenedRoundedModulus_dominates z

theorem norm_tailSlot_le_rounded_boundary (r s : ℤ) (a : ℤ × DetuningIntegerComplex)
    (h : (2*(s-a.1)-1).natAbs ≤ (2*(r-a.1)-1).natAbs) :
    ‖detuningIntToComplex a.2/(10000000*((2*(r-a.1)-1 : ℤ) : ℂ))‖ ≤
      (sharpenedTailSlotRounding s a : ℝ)/100000000 := by
  refine le_trans ?_ (norm_tailSlot_le_rounded_at s a)
  simp only [norm_div,norm_mul,Complex.norm_intCast]
  have h' : ((2*(s-a.1)-1).natAbs : ℝ) ≤ ((2*(r-a.1)-1).natAbs : ℝ) := by exact_mod_cast h
  have hR : |((2*(s-a.1)-1 : ℤ) : ℝ)| ≤ |((2*(r-a.1)-1 : ℤ) : ℝ)| := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using h'
  have hS : 0 < |((2*(s-a.1)-1 : ℤ) : ℝ)| := by
    exact_mod_cast (abs_pos.mpr (show (2*(s-a.1)-1 : ℤ) ≠ 0 by omega))
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (by norm_num) hS)
    (mul_le_mul_of_nonneg_left hR (by norm_num))

def sharpenedTailGroupNumerator (r : ℤ)
    (t : HorizontalLaurentKey × List (ℤ × DetuningIntegerComplex)) : ℕ :=
  (t.2.map fun a => sharpenedTailSlotRounding r a).sum * (100000*iterationSeedMilli t.1.2.1.1)

def sharpenedTailTableRow (a : Fin 10) (r : ℤ) : ℕ :=
  ((highLocalGroupTable a).map (sharpenedTailGroupNumerator r)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem sharpenedTailTable_boundary (a : Fin 10) :
    let n := (a.val : ℤ)-5
    let C := 754953*signedWeightMilli n*(100000*iterationSeedMilli n)
    10*sharpenedTailTableRow a (-29) ≤ C ∧ 10*sharpenedTailTableRow a 29 ≤ C := by
  fin_cases a <;> decide +kernel

end PeriodicAcoustic.Class62

