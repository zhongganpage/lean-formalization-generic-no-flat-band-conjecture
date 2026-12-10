import PeriodicAcoustic.Class59SignedComparison
import PeriodicAcoustic.AxialProjection

/-! The finite Class 59 signed estimate rules out a physical L² kernel
once the signed pairing and the positive tail bound have been obtained. -/

open UnitAddTorus

namespace PeriodicAcoustic.Class59

noncomputable section

/-- The physical norm of the pair of axial rows j and -1-j. -/
def axialPairNorm (f : CellL2) (j : Fin 6) : ℝ :=
  Real.sqrt (‖axialL2Projection (j.val : ℤ) f‖ ^ 2 +
    ‖axialL2Projection (-1 - (j.val : ℤ)) f‖ ^ 2)

theorem axialPairNorm_sq (f : CellL2) (j : Fin 6) :
    axialPairNorm f j ^ 2 = ‖axialL2Projection (j.val : ℤ) f‖ ^ 2 +
      ‖axialL2Projection (-1 - (j.val : ℤ)) f‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The signed comparison is applied to the actual reflected axial
projections. Each exterior row is controlled by its positive tail term. -/
theorem physicalValue_eq_zero_of_signedComparison (f : CellL2) {tail signed : ℝ}
    (htail : 0 ≤ tail) (hsigned : signed = 0)
    (hPhysical : gapForm (axialPairNorm f) - errorForm (axialPairNorm f) + tail ≤ signed)
    (hOutside : ∀ n : ℤ, n < -6 ∨ 6 ≤ n →
      (1/25 : ℝ) * |(n : ℝ) + 1/2| * ‖axialL2Projection n f‖ ^ 2 ≤ tail) :
    f = 0 := by
  obtain ⟨hp, ht⟩ := pairNorms_and_tail_eq_zero htail hsigned hPhysical
  have hpairs (j : Fin 6) :
      axialL2Projection (j.val : ℤ) f = 0 ∧
        axialL2Projection (-1 - (j.val : ℤ)) f = 0 := by
    have he := axialPairNorm_sq f j
    rw [hp] at he
    change (0 : ℝ)^2 = _ at he
    constructor
    · apply norm_eq_zero.mp
      nlinarith only [he, sq_nonneg ‖axialL2Projection (j.val : ℤ) f‖,
        sq_nonneg ‖axialL2Projection (-1 - (j.val : ℤ)) f‖]
    · apply norm_eq_zero.mp
      nlinarith only [he, sq_nonneg ‖axialL2Projection (j.val : ℤ) f‖,
        sq_nonneg ‖axialL2Projection (-1 - (j.val : ℤ)) f‖]
  have hrow (n : ℤ) : axialL2Projection n f = 0 := by
    by_cases h : n < -6 ∨ 6 ≤ n
    · have hn : (n : ℝ) + 1/2 ≠ 0 := by
        rcases h with hneg | hpos
        · have hn : (n : ℝ) < -6 := by exact_mod_cast hneg
          exact ne_of_lt (by linarith only [hn])
        · have hn : (6 : ℝ) ≤ n := by exact_mod_cast hpos
          exact ne_of_gt (by linarith only [hn])
      have hco : 0 < (1/25 : ℝ) * |(n : ℝ) + 1/2| :=
        mul_pos (by norm_num) (abs_pos.mpr hn)
      have hh := hOutside n h
      rw [ht] at hh
      by_contra hz
      exact (not_lt_of_ge hh) (mul_pos hco (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    · by_cases hn : 0 ≤ n
      · let j : Fin 6 := ⟨n.toNat, by omega⟩
        have hj : (j.val : ℤ) = n := by dsimp [j]; omega
        simpa only [hj] using (hpairs j).1
      · let j : Fin 6 := ⟨(-1 - n).toNat, by omega⟩
        have hj : (-1 : ℤ) - (j.val : ℤ) = n := by dsimp [j]; omega
        simpa only [hj] using (hpairs j).2
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr]
  have h := congrArg (fun f : CellL2 => mFourierCoeff f n) (hrow (n 0))
  simpa only [axialL2Projection_coeff, eq_self, ite_true] using h

end
end PeriodicAcoustic.Class59
