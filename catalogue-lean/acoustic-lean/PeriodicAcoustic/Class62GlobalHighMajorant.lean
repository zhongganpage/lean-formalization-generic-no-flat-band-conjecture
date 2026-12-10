import PeriodicAcoustic.Class62GlobalHighKernel
import PeriodicAcoustic.Class62GlobalHighCoefficientTerms

/-! The whole-lattice physical high error is dominated by the exact
unrounded coefficient magnitudes on the horizontal-row pairs. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65

def horizontalKeyRowMass (f : CellL2) (k : HorizontalLaurentKey) : ℝ :=
  ‖horizontalRowAt f k.1‖ * ‖horizontalRowAt f k.2.1‖

def fullHighCoefficientMajorant (strip : ℕ) (f : CellL2) (k : HorizontalLaurentKey) : ℝ :=
  ‖GaussianRat.toComplex (fullHighCoefficient strip k)‖ * horizontalKeyRowMass f k

private def highRawKey (a : HighLaurentSlot × ℤ) : HorizontalLaurentKey :=
  highSlotKey a.1 a.2

private def highRawMajorant (strip : ℕ) (f : CellL2) (a : HighLaurentSlot × ℤ) : ℝ :=
  ‖GaussianRat.toComplex (highSlotCoefficient strip a.1 a.2)‖ *
    horizontalKeyRowMass f (highRawKey a)

private theorem highRawMajorant_nonneg (strip : ℕ) (f : CellL2) (a : HighLaurentSlot × ℤ) :
    0 ≤ highRawMajorant strip f a := by
  unfold highRawMajorant horizontalKeyRowMass
  positivity

private theorem summable_highRawMajorant (strip : ℕ) (f : CellL2) :
    Summable (highRawMajorant strip f) := by
  apply (summable_prod_of_nonneg (highRawMajorant_nonneg strip f)).mpr
  refine ⟨?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  intro slot
  obtain ⟨C,hC,hc⟩ := norm_highSlotCoefficient_bounded strip slot
  let k := highSlotKey slot 0
  let a (r : ℤ) := ‖horizontalFourierRow f k.1.1 (r+k.1.2)‖
  let b (r : ℤ) := ‖horizontalFourierRow f k.2.1.1 (r+k.2.1.2)‖
  have ha : Summable (fun r => a r ^ 2) := by
    simpa only [a, sub_neg_eq_add] using summable_horizontalRow_norm_sq_over_vertical f k.1.1 (-k.1.2)
  have hb : Summable (fun r => b r ^ 2) := by
    simpa only [b, sub_neg_eq_add] using summable_horizontalRow_norm_sq_over_vertical f k.2.1.1 (-k.2.1.2)
  apply ((ha.add hb).mul_left (C/2)).of_nonneg_of_le (fun r => highRawMajorant_nonneg strip f (slot,r))
  intro r
  unfold highRawMajorant highRawKey horizontalKeyRowMass horizontalRowAt
  rw [highSlotKey_translate]
  change ‖GaussianRat.toComplex (highSlotCoefficient strip slot r)‖ * (a r * b r) ≤ _
  calc
    _ ≤ C*(a r*b r) := mul_le_mul_of_nonneg_right (hc r) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ (C/2)*(a r^2+b r^2) := by
      have h := mul_nonneg hC (sq_nonneg (a r-b r))
      linarith only [h]

private theorem highCoefficientMajorant_le_fiber (strip : ℕ) (f : CellL2) (k : HorizontalLaurentKey) :
    fullHighCoefficientMajorant strip f k ≤
      ∑' a : {a : HighLaurentSlot × ℤ // highRawKey a = k}, highRawMajorant strip f a := by
  classical
  let w := horizontalKeyRowMass f k
  have hw : 0 ≤ w := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let G := highSlotContribution strip k
  have hC : fullHighCoefficient strip k = ∑ slot, G slot :=
    fullHighCoefficient_eq_slot_sum strip k
  have hb :
      fullHighCoefficientMajorant strip f k ≤
        ∑ slot, ‖GaussianRat.toComplex (G slot)‖ * w := by
    unfold fullHighCoefficientMajorant
    change ‖GaussianRat.toComplex (fullHighCoefficient strip k)‖ * w ≤ _
    rw [hC, map_sum, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) hw
  apply hb.trans_eq
  let s : Set (HighLaurentSlot × ℤ) := {x | highRawKey x = k}
  let F := s.indicator (highRawMajorant strip f)
  have hF : Summable F := (summable_highRawMajorant strip f).indicator s
  change _ = ∑' a : s, highRawMajorant strip f a
  rw [tsum_subtype, hF.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro slot _
  let r := k.1.2-(highSlotKey slot 0).1.2
  have he (j : ℤ) (hj : highSlotKey slot j = k) : j = r := by
    have hs := highSlotKey_outputVert slot j
    rw [hj] at hs
    dsimp [r]
    omega
  rw [tsum_eq_single r]
  · by_cases hh : highSlotKey slot r = k
    · simp [G, highSlotContribution, F, s, highRawMajorant, highRawKey, r, hh, w]
    · simp [G, highSlotContribution, F, s, highRawKey, r, hh]
  · intro j hj
    have hh : highSlotKey slot j ≠ k := fun h => hj (he j h)
    simp [F, s, highRawKey, hh]

/-- The unrounded absolute grouped coefficient matrix is summable against
the squared-integrable physical row profile. -/
theorem summable_fullHighCoefficientMajorant (strip : ℕ) (f : CellL2) :
    Summable (fullHighCoefficientMajorant strip f) := by
  have hs := summable_highRawMajorant strip f
  let E := Equiv.sigmaFiberEquiv highRawKey
  have hGroup := (E.summable_iff.mpr hs).sigma'
    (fun _ => hs.comp_injective Subtype.val_injective)
  exact hGroup.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (highCoefficientMajorant_le_fiber strip f)

/-- The full high part of the physical removed term is bounded by the
unrounded coefficient matrix applied to the actual vertical row profile. -/
theorem abs_exterior_crossing_sum_le_fullHighCoefficientMajorant {e β : ℝ}
    (strip : ℕ) (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u
    |∑' r : ℤ, if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
      -2 * ∑ n : Fin 4, (horizontalSecondCenterPairing f (highLaurentTop n) r).re| ≤
      ∑' k, fullHighCoefficientMajorant strip f k := by
  dsimp only
  let f := formGraphValue 0 u
  rw [← fullHighLaurentPairing_re_eq_exterior strip u hu]
  let A (k : HorizontalLaurentKey) :=
    GaussianRat.toComplex (fullHighCoefficient strip k) * horizontalLaurentUnitPairing f k
  have hA (k : HorizontalLaurentKey) : ‖A k‖ ≤ fullHighCoefficientMajorant strip f k := by
    dsimp only [A]
    rw [norm_mul, fullHighCoefficientMajorant]
    exact mul_le_mul_of_nonneg_left (norm_horizontalLaurentUnitPairing_le f k) (norm_nonneg _)
  have h := summable_fullHighCoefficientMajorant strip f
  have hS := h.of_nonneg_of_le (fun k => norm_nonneg (A k)) hA
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hS).trans
    (hS.tsum_le_tsum hA h))

end PeriodicAcoustic.Class62

