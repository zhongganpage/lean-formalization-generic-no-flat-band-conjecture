import PeriodicAcoustic.Class62FullLowPhysical
import PeriodicAcoustic.Class62FullPhysicalRows
import PeriodicAcoustic.Class62FullHighRows
import PeriodicAcoustic.Class62ConditionalCutoff

/-! The source comparison is the symmetric low rounded matrix plus
the unrounded exact high coefficient magnitudes. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

def sharpenedComparisonEntry (p q : DetuningRow) : ℝ :=
  roundedLowEntry sharpenedGrid p q + fullHighEntry sharpenedGrid.strip p q

theorem sharpenedComparisonEntry_nonneg (p q : DetuningRow) :
    0 ≤ sharpenedComparisonEntry p q :=
  add_nonneg (roundedLowEntry_nonneg _ _ _) (fullHighEntry_nonneg _ _ _)

theorem sharpenedComparisonEntry_symm (p q : DetuningRow) :
    sharpenedComparisonEntry p q = sharpenedComparisonEntry q p := by
  unfold sharpenedComparisonEntry
  rw [roundedLowEntry_symm sharpenedGrid p q, fullHighEntry_symm sharpenedGrid.strip p q]

theorem fullHighEntry_row_finite (strip : ℕ) (p : DetuningRow) :
    Function.HasFiniteSupport (fullHighEntry strip p) := by
  let Q := (localHighKeySet p).image fun k => k.2.1
  apply Q.finite_toSet.subset
  intro q hq
  by_contra hOut
  apply hq
  unfold fullHighEntry
  have hZero (h : ℤ) : fullHighCoefficient strip (p,q,h) = 0 := by
    apply fullHighCoefficient_zero_off_local_keys
    intro hk
    exact hOut (Finset.mem_image.mpr ⟨(p,q,h),hk,rfl⟩)
  simp [hZero]

theorem sharpenedComparisonEntry_row_summable (w : DetuningRow → ℝ) (p : DetuningRow) :
    Summable (fun q => sharpenedComparisonEntry p q*w q) := by
  have hL : Function.HasFiniteSupport (fun q => roundedLowEntry sharpenedGrid p q*w q) :=
    (roundedLowEntry_row_finite sharpenedGrid p).subset (fun q h hz => h (by simp [hz]))
  have hH : Function.HasFiniteSupport (fun q => fullHighEntry sharpenedGrid.strip p q*w q) :=
    (fullHighEntry_row_finite sharpenedGrid.strip p).subset (fun q h hz => h (by simp [hz]))
  simpa only [sharpenedComparisonEntry,add_mul] using
    (summable_of_hasFiniteSupport hL).add (summable_of_hasFiniteSupport hH)

theorem neg_secondCenterPairing_le_sharpenedComparison {β e : ℝ}
    (hβ : HorizontalSquaresAvoid e 293 12 β)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (hSum : Summable (fun pq : DetuningRow × DetuningRow =>
      sharpenedComparisonEntry pq.1 pq.2*horizontalRowNorm (formGraphValue 0 u) pq.1*
        horizontalRowNorm (formGraphValue 0 u) pq.2)) :
    -secondCenterPairing u ≤
      ∑' pq : DetuningRow × DetuningRow, sharpenedComparisonEntry pq.1 pq.2*
        horizontalRowNorm (formGraphValue 0 u) pq.1*horizontalRowNorm (formGraphValue 0 u) pq.2 := by
  let f := formGraphValue 0 u
  let z := horizontalRowNorm f
  let H (pq : DetuningRow × DetuningRow) :=
    fullHighEntry sharpenedGrid.strip pq.1 pq.2*z pq.1*z pq.2
  let L (pq : DetuningRow × DetuningRow) :=
    roundedLowEntry sharpenedGrid pq.1 pq.2*z pq.1*z pq.2
  have hH : Summable H := hSum.of_nonneg_of_le (fun pq => by
    unfold H; exact mul_nonneg (mul_nonneg (fullHighEntry_nonneg _ _ _) (horizontalRowNorm_nonneg _ _))
      (horizontalRowNorm_nonneg _ _)) (fun pq => by
    unfold H sharpenedComparisonEntry
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (roundedLowEntry_nonneg _ _ _)) (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _))
  have hL : Summable L := hSum.of_nonneg_of_le (fun pq => by
    unfold L; exact mul_nonneg (mul_nonneg (roundedLowEntry_nonneg _ _ _) (horizontalRowNorm_nonneg _ _))
      (horizontalRowNorm_nonneg _ _)) (fun pq => by
    unfold L sharpenedComparisonEntry
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (fullHighEntry_nonneg _ _ _)) (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _))
  have hLow := neg_lowCrossingSum_le_roundedLowEntry hβ u hu
  change (-2)*_ ≤ ∑' pq, L pq at hLow
  have hHigh := abs_exterior_crossing_sum_le_fullHighCoefficientMajorant sharpenedGrid.strip u hu
  dsimp only at hHigh
  rw [← fullHighLaurentPairing_re_eq_exterior sharpenedGrid.strip u hu,
    tsum_fullHighMajorant_eq_fullHighEntry] at hHigh
  rw [secondCenterPairing_eq_inside_sub_fullHigh sharpenedGrid.strip u hu,neg_sub,sub_eq_add_neg,← neg_mul]
  refine (add_le_add ((le_abs_self _).trans hHigh) hLow).trans_eq ?_
  rw [← hH.tsum_add hL]
  apply tsum_congr
  intro pq
  unfold H L sharpenedComparisonEntry
  ring

theorem sharpened_physical_comparison_of_rows {β e : ℝ}
    (hβ : HorizontalSquaresAvoid e 293 12 β)
    (w : DetuningRow → ℝ) (hw : ∀ p, 0 < w p)
    (hRows : ∀ p, (∑' q, sharpenedComparisonEntry p q*w q) ≤
      (989344/1000000 : ℝ)*fullSignedRowWeight p*w p)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) :
    -secondCenterPairing u ≤ (989344/1000000 : ℝ)*signedCorePhysical (formGraphValue 0 u) := by
  let f := formGraphValue 0 u
  obtain ⟨hS,hQ⟩ := summable_weighted_row_quadratic sharpenedComparisonEntry w
    (horizontalRowNorm f) fullSignedRowWeight (989344/1000000 : ℝ)
    sharpenedComparisonEntry_nonneg sharpenedComparisonEntry_symm hw (horizontalRowNorm_nonneg f)
    (fun p => mul_nonneg (by norm_num) (fullSignedRowWeight_nonneg p))
    (sharpenedComparisonEntry_row_summable w) hRows (summable_fullSignedRowMass f)
  rw [← signedCorePhysical_eq_fullSignedRows] at hQ
  exact (neg_secondCenterPairing_le_sharpenedComparison hβ u hu hS).trans hQ

theorem noFlatOn_sharpenedCutoff_of_global_row_certificate
    (w : DetuningRow → ℝ) (hw : ∀ p, 0 < w p)
    (hRows : ∀ p, (∑' q, sharpenedComparisonEntry p q*w q) ≤
      (989344/1000000 : ℝ)*fullSignedRowWeight p*w p) :
    NoFlatOn Class49.tensor.field (Set.Ici (372664*Real.pi^2)) := by
  apply noFlatOn_sharpenedCutoff_of_physical_comparison
  intro e β hβ
  exact sharpened_physical_comparison_of_rows hβ w hw hRows

end PeriodicAcoustic.Class62

