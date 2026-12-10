import PeriodicAcoustic.Class62GlobalHighMajorant
import PeriodicAcoustic.Class62GlobalHighSymmetry
import PeriodicAcoustic.Class62PhysicalRowEndpoint
import PeriodicAcoustic.Class62RoundedPhysicalEdges

/-! Whole-lattice physical row weights, with the signed core diagonal
extended by zero. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

def fullSignedRowWeight (p : DetuningRow) : ℝ :=
  if p.1 ∈ signedCoreLabels then (signedWeightMilli p.1 : ℝ)/1000 else 0

theorem fullSignedRowWeight_nonneg (p : DetuningRow) : 0 ≤ fullSignedRowWeight p := by
  unfold fullSignedRowWeight
  split <;> positivity

theorem fullSignedRowWeight_le_two (p : DetuningRow) : fullSignedRowWeight p ≤ 2 := by
  unfold fullSignedRowWeight
  split
  · have h : signedWeightMilli p.1 ≤ 2000 := by unfold signedWeightMilli; split <;> decide
    have h' : (signedWeightMilli p.1 : ℝ) ≤ 2000 := by exact_mod_cast h
    linarith only [h']
  · norm_num

theorem summable_fullSignedRowMass (f : CellL2) :
    Summable (fun p : DetuningRow => fullSignedRowWeight p*horizontalRowNorm f p^2) := by
  refine ((hasSum_horizontalFourierRow_norm_sq f).summable.mul_left (2 : ℝ)).of_nonneg_of_le
    (fun p => mul_nonneg (fullSignedRowWeight_nonneg p) (sq_nonneg _)) ?_
  intro p
  exact mul_le_mul_of_nonneg_right (fullSignedRowWeight_le_two p) (sq_nonneg _)

theorem signedCorePhysical_eq_fullSignedRows (f : CellL2) :
    signedCorePhysical f = ∑' p : DetuningRow, fullSignedRowWeight p*horizontalRowNorm f p^2 := by
  rw [(summable_fullSignedRowMass f).tsum_prod, signedCorePhysical_eq_horizontal]
  symm
  rw [tsum_eq_sum (s := signedCoreLabels)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [fullSignedRowWeight,ite_eq_left hn,horizontalRowNorm,tsum_mul_left]
  · intro n hn
    simp [fullSignedRowWeight,hn]

theorem tsum_fullHighMajorant_eq_fullHighEntry (strip : ℕ) (f : CellL2) :
    (∑' k, fullHighCoefficientMajorant strip f k) =
      ∑' pq : DetuningRow × DetuningRow,
        fullHighEntry strip pq.1 pq.2*horizontalRowNorm f pq.1*horizontalRowNorm f pq.2 := by
  let e : (DetuningRow × DetuningRow) × ℤ ≃ HorizontalLaurentKey := Equiv.prodAssoc _ _ _
  let F := fullHighCoefficientMajorant strip f
  let G : (DetuningRow × DetuningRow) × ℤ → ℝ := F ∘ e
  have hG : Summable G := e.summable_iff.mpr (summable_fullHighCoefficientMajorant strip f)
  rw [← e.tsum_eq F]
  change (∑' pq, G pq) = _
  rw [hG.tsum_prod]
  apply tsum_congr
  intro pq
  change (∑' h : ℤ, ‖GaussianRat.toComplex (fullHighCoefficient strip (pq.1,pq.2,h))‖ *
    (horizontalRowNorm f pq.1 * horizontalRowNorm f pq.2)) = _
  rw [tsum_mul_right,fullHighEntry,mul_assoc]

end PeriodicAcoustic.Class62

