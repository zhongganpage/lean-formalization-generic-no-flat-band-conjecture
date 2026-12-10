import PeriodicAcoustic.Class65GlobalHighPairing

/-! The removed physical center term is the sum of the low crossing
pairings and the signed combined high Laurent pairing. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

theorem neg_physicalRemovedCenter_eq_high_sub_low (p : DetuningRegime) (e β : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u;
    -p.physicalRemovedCenter u =
      (∑' k, GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k).re-
      2*(∑ n : Fin 2, ∑' r : ℤ, p.horizontalLowOppositePairing f (n.val : ℤ) r).re := by
  dsimp only
  let f := formGraphValue 0 u
  rw [p.fullHighLaurentPairing_re_eq_highCrossings β e u hu, p.physicalRemovedCenter_eq_horizontal u]
  change -(2*(∑ n ∈ ({0,1} : Finset ℤ), ∑' r : ℤ, p.horizontalOppositePairing f n r).re) =
    -2*(∑ n : Fin 2, ∑' r : ℤ, p.horizontalHighOppositePairing f (n.val : ℤ) r).re-
      2*(∑ n : Fin 2, ∑' r : ℤ, p.horizontalLowOppositePairing f (n.val : ℤ) r).re
  have hFin (M : ℤ → ℂ) :
      (∑ n ∈ ({0,1} : Finset ℤ), M n) = ∑ n : Fin 2, M (n.val : ℤ) := by
    simp [Fin.sum_univ_two]
  have hSplit (n : ℤ) :
      (∑' r : ℤ, p.horizontalOppositePairing f n r) =
        (∑' r : ℤ, p.horizontalLowOppositePairing f n r)+
        (∑' r : ℤ, p.horizontalHighOppositePairing f n r) := by
    rw [← (p.summable_horizontalLowOppositePairing f n).tsum_add (p.summable_horizontalHighOppositePairing f n)]
    apply tsum_congr
    intro r
    by_cases h : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip <;>
      simp [horizontalLowOppositePairing, horizontalHighOppositePairing, h]
  rw [hFin]
  simp only [hSplit, Finset.sum_add_distrib, Complex.add_re]
  ring

def roundedLaurentErrorTerm (p : DetuningRegime) (f : CellL2) (k : HorizontalLaurentKey) : ℝ :=
  ((sharpenedRoundedModulus (p.fullHighLaurentCoefficient k) : ℝ)/100000000)*
    ‖horizontalRowAt f k.1‖*‖horizontalRowAt f k.2.1‖

theorem norm_combinedLaurentTerm_le_rounded (p : DetuningRegime) (f : CellL2)
    (k : HorizontalLaurentKey) :
    ‖GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k‖ ≤
      p.roundedLaurentErrorTerm f k := by
  unfold roundedLaurentErrorTerm
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (sharpenedRoundedModulus_dominates _) (norm_horizontalLaurentUnitPairing_le f k)
    (norm_nonneg _) (by positivity)

/-- Take moduli and round only after the infinite physical Laurent
series has been grouped by its exact keys. -/
theorem abs_fullHighLaurentPairing_le_rounded (p : DetuningRegime) (f : CellL2)
    (hSum : Summable (p.roundedLaurentErrorTerm f)) :
    |(∑' k, GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k).re| ≤
      ∑' k, p.roundedLaurentErrorTerm f k := by
  have h := hSum.of_nonneg_of_le (fun k => norm_nonneg
    (GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k))
    (p.norm_combinedLaurentTerm_le_rounded f)
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm h).trans
    (h.tsum_le_tsum (p.norm_combinedLaurentTerm_le_rounded f) hSum))

end PeriodicAcoustic.Class65.DetuningRegime
