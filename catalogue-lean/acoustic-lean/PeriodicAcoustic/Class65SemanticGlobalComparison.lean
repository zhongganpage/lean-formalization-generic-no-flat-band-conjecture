import PeriodicAcoustic.Class65GlobalLowPairing
import PeriodicAcoustic.Class65UnroundedHighMajorant
import PeriodicAcoustic.Class65RoundedGlobalEndpoint

/-! The actual global Class 65 error is controlled by the explicit low
placement matrix plus the symmetric unrounded high Laurent matrix. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 (outerLabel)
open Class62

def globalErrorWeight (p : DetuningRegime) (i j : DetuningRow) : ℝ :=
  p.roundedLowWeight i j+p.highWeight i j

def physicalRowWeight (p : DetuningRegime) (i : DetuningRow) : ℝ :=
  (p.diagonalWeightMilli i.1 : ℝ)/1000

theorem globalErrorWeight_nonneg (p : DetuningRegime) (i j : DetuningRow) :
    0 ≤ p.globalErrorWeight i j := add_nonneg (p.roundedLowWeight_nonneg i j) (p.highWeight_nonneg i j)

theorem globalErrorWeight_symmetric (p : DetuningRegime) (i j : DetuningRow) :
    p.globalErrorWeight i j = p.globalErrorWeight j i := by
  rw [globalErrorWeight, globalErrorWeight, p.roundedLowWeight_symmetric i j, p.highWeight_symmetric i j]

theorem globalErrorWeight_summable_row (p : DetuningRegime) (x : DetuningRow → ℝ) (i : DetuningRow) :
    Summable (fun j => p.globalErrorWeight i j*x j) := by
  have hLo : Function.HasFiniteSupport (p.roundedLowWeight i) := by
    apply (p.roundedLowWeight_finite_pairs.image Prod.snd).subset
    intro j hj
    exact ⟨(i,j),hj,rfl⟩
  have hHi := p.highWeight_finite_row i
  have hL : Function.HasFiniteSupport (fun j => p.roundedLowWeight i j*x j) :=
    hLo.subset (fun j h => fun hz => h (by simp [hz]))
  have hH : Function.HasFiniteSupport (fun j => p.highWeight i j*x j) :=
    hHi.subset (fun j h => fun hz => h (by simp [hz]))
  simpa only [globalErrorWeight, add_mul] using
    (summable_of_hasFiniteSupport hL).add (summable_of_hasFiniteSupport hH)

private theorem physicalRowWeight_nonneg (p : DetuningRegime) (i : DetuningRow) :
    0 ≤ p.physicalRowWeight i := by unfold physicalRowWeight; positivity

private theorem physicalRowWeight_le_two (p : DetuningRegime) (i : DetuningRow) :
    p.physicalRowWeight i ≤ 2 := by
  have h (j : Fin 5) : p.diagonalMilli j ≤ 2000 := by cases p <;> fin_cases j <;> decide +kernel
  have hw : p.diagonalWeightMilli i.1 ≤ 2000 := by
    unfold diagonalWeightMilli
    dsimp only
    split
    · exact h _
    · norm_num
  unfold physicalRowWeight
  have hw' : (p.diagonalWeightMilli i.1 : ℝ) ≤ 2000 := by exact_mod_cast hw
  linarith only [hw']

private theorem diagonalWeightMilli_eq_zero_off (p : DetuningRegime) (n : ℤ)
    (hn : ¬ (-5 ≤ n ∧ n ≤ 4)) : p.diagonalWeightMilli n = 0 := by
  unfold diagonalWeightMilli
  rw [dite_eq_right (by omega)]

private theorem diagonalWeightMilli_label (p : DetuningRegime) (j : Bool × Fin 5) :
    p.diagonalWeightMilli (outerLabel j.1 j.2.val) = p.diagonalMilli j.2 := by
  have h : ∀ k : Bool × Fin 5,
      p.diagonalWeightMilli (outerLabel k.1 k.2.val) = p.diagonalMilli k.2 := by
    cases p <;> decide +kernel
  exact h j

private theorem traceLabel_image :
    (Finset.univ : Finset (Bool × Fin 5)).image (fun j => outerLabel j.1 j.2.val) =
      Finset.Icc (-5 : ℤ) 4 := by decide +kernel

theorem summable_fullPhysicalRowMass (p : DetuningRegime) (f : CellL2) :
    Summable (fun i : DetuningRow => p.physicalRowWeight i*horizontalRowNorm f i^2) := by
  have h := (hasSum_horizontalFourierRow_norm_sq f).summable
  exact (h.mul_left (2 : ℝ)).of_nonneg_of_le
    (fun i => mul_nonneg (p.physicalRowWeight_nonneg i) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_right (p.physicalRowWeight_le_two i) (sq_nonneg _))

theorem physicalTraceDiagonal_eq_fullRowMass (p : DetuningRegime) (f : CellL2) :
    p.physicalTraceDiagonal f = ∑' i : DetuningRow, p.physicalRowWeight i*horizontalRowNorm f i^2 := by
  rw [(p.summable_fullPhysicalRowMass f).tsum_prod]
  simp only [physicalRowWeight, horizontalRowNorm, tsum_mul_left]
  rw [tsum_eq_sum (s := Finset.Icc (-5 : ℤ) 4)]
  · rw [← traceLabel_image, Finset.sum_image]
    · simp only [p.diagonalWeightMilli_label, Fintype.sum_prod_type]
      exact p.physicalTraceDiagonal_eq_horizontal f
    · intro a _ b _ h
      have he : traceRowLabel (a,0) = traceRowLabel (b,0) := by
        exact Prod.ext h rfl
      exact congrArg Prod.fst (traceRowLabel_injective he)
  · intro n hn
    rw [p.diagonalWeightMilli_eq_zero_off n (fun hn' => hn (Finset.mem_Icc.mpr hn'))]
    simp

/-- The literal physical error is no larger than its full symmetric
global comparison. No separate bound on the removed pairing is assumed. -/
theorem neg_physicalRemovedCenter_le_globalError (p : DetuningRegime) {β e : ℝ}
    (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0)
    (hSum : Summable (fun ij : DetuningRow × DetuningRow =>
      p.globalErrorWeight ij.1 ij.2*horizontalRowNorm (formGraphValue 0 u) ij.1*
        horizontalRowNorm (formGraphValue 0 u) ij.2)) :
    -p.physicalRemovedCenter u ≤
      ∑' ij : DetuningRow × DetuningRow, p.globalErrorWeight ij.1 ij.2*
        horizontalRowNorm (formGraphValue 0 u) ij.1*horizontalRowNorm (formGraphValue 0 u) ij.2 := by
  let f := formGraphValue 0 u
  let z := horizontalRowNorm f
  have hH : Summable (fun ij : DetuningRow × DetuningRow => p.highWeight ij.1 ij.2*z ij.1*z ij.2) :=
    hSum.of_nonneg_of_le (fun ij => mul_nonneg (mul_nonneg
      (p.highWeight_nonneg ij.1 ij.2) (horizontalRowNorm_nonneg f ij.1)) (horizontalRowNorm_nonneg f ij.2)) (fun ij =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (p.roundedLowWeight_nonneg ij.1 ij.2)) (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _))
  have hL : Summable (fun ij : DetuningRow × DetuningRow => p.roundedLowWeight ij.1 ij.2*z ij.1*z ij.2) :=
    hSum.of_nonneg_of_le (fun ij => mul_nonneg (mul_nonneg
      (p.roundedLowWeight_nonneg ij.1 ij.2) (horizontalRowNorm_nonneg f ij.1)) (horizontalRowNorm_nonneg f ij.2)) (fun ij =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (p.highWeight_nonneg ij.1 ij.2)) (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _))
  have hh := p.abs_fullHighLaurentPairing_le_highWeight f hH
  have hl := p.neg_lowCrossingSum_le_roundedLowWeight hβ u hu
  rw [p.neg_physicalRemovedCenter_eq_high_sub_low e β u hu, sub_eq_add_neg]
  have hR := add_le_add ((le_abs_self _).trans hh) (by simpa only [neg_mul] using hl)
  refine hR.trans_eq ?_
  change (∑' ij : DetuningRow × DetuningRow, p.highWeight ij.1 ij.2*z ij.1*z ij.2) +
    (∑' ij : DetuningRow × DetuningRow, p.roundedLowWeight ij.1 ij.2*z ij.1*z ij.2) =
      ∑' ij : DetuningRow × DetuningRow, p.globalErrorWeight ij.1 ij.2*z ij.1*z ij.2
  rw [add_comm, ← hL.tsum_add hH]
  apply tsum_congr
  intro ij
  unfold globalErrorWeight
  ring

/-- The global strict row certificate, when its inequalities are given
for the exact semantic comparison, implies the physical kernel exclusion. -/
theorem normalizedPencil_injective_of_globalError_rows (p : DetuningRegime) {β e ρ : ℝ}
    (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β) (hρ : ρ < 1)
    (x : DetuningRow → ℝ) (hx : ∀ i, 0 < x i)
    (hRows : ∀ i, (∑' j, p.globalErrorWeight i j*x j) ≤ ρ*p.physicalRowWeight i*x i) :
    Function.Injective (p.normalizedPencil e (zeroVerticalPhase β)) := by
  have hG (i : DetuningRow) : 0 ≤ ρ*p.physicalRowWeight i := by
    have hi := (tsum_nonneg (fun j => mul_nonneg (p.globalErrorWeight_nonneg i j) (hx j).le)).trans (hRows i)
    exact le_of_not_gt (fun hj => (not_lt_of_ge hi) (mul_neg_of_neg_of_pos hj (hx i)))
  have hZero (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) : u = 0 := by
    let f := formGraphValue 0 u
    obtain ⟨hSum,hQ⟩ := Class62.summable_weighted_row_quadratic p.globalErrorWeight x
      (horizontalRowNorm f) p.physicalRowWeight ρ p.globalErrorWeight_nonneg p.globalErrorWeight_symmetric
      hx (horizontalRowNorm_nonneg f) hG (p.globalErrorWeight_summable_row x) hRows (p.summable_fullPhysicalRowMass f)
    rw [← p.physicalTraceDiagonal_eq_fullRowMass f] at hQ
    exact p.kernel_eq_zero_of_removedCenter_ratio e (zeroVerticalPhase β) u hu hρ
      ((p.neg_physicalRemovedCenter_le_globalError hβ u hu hSum).trans hQ)
  intro u v h
  exact sub_eq_zero.mp (hZero (u-v) (by rw [map_sub,h,sub_self]))

end PeriodicAcoustic.Class65.DetuningRegime
