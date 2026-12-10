import PeriodicAcoustic.Class62SecondCenterHorizontal
import PeriodicAcoustic.Class62HorizontalEdgeCosts
import PeriodicAcoustic.Class65HorizontalVerticalSummability

/-! Absolute convergence and the exact real vertical sums of the four
removed physical links. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65 Class49.AnalyticStrip

private theorem horizontalShift_zero (v : Horizontal) : horizontalShift 0 v = v := by
  apply lp.ext
  funext m
  simp only [horizontalShift_apply, sub_zero]

private theorem summable_secondCenter_forward (f : CellL2) (n : ℤ) :
    Summable (fun r : ℤ => inner ℂ
      (horizontalFourierRow f n r)
      (secondCenterShiftCoefficient n • horizontalFourierRow f (n-2) (r-1))) := by
  simpa only [horizontalShift_zero] using
    summable_horizontalVerticalPairing f n (n-2) 0 1 (fun _ => secondCenterShiftCoefficient n)
      (norm_nonneg _) (fun _ => le_rfl)

/-- The upward physical crossing terms have absolutely summable real
parts on the vertical axis. -/
theorem summable_horizontalSecondCenterPairing_re (f : CellL2) (n : ℤ) :
    Summable (fun r : ℤ => (horizontalSecondCenterPairing f n r).re) := by
  have h := (Complex.reCLM.hasSum
    (summable_secondCenter_forward f n).hasSum).summable
  apply h.congr
  intro r
  unfold horizontalSecondCenterPairing
  change (inner ℂ _ _).re = (inner ℂ _ _).re
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]

theorem secondCenterPairing_eq_sum_vertical_real (u : formGraph 0) :
    secondCenterPairing u =
      2 * ∑ n ∈ ({-1,0,1,2} : Finset ℤ), ∑' r : ℤ,
        (horizontalSecondCenterPairing (formGraphValue 0 u) n r).re := by
  rw [secondCenterPairing_eq_horizontal, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  let f := formGraphValue 0 u
  let F (r : ℤ) := inner ℂ (horizontalFourierRow f n r)
    (secondCenterShiftCoefficient n • horizontalFourierRow f (n-2) (r-1))
  have hF : Summable F := summable_secondCenter_forward f n
  have h := (Complex.reCLM.hasSum hF.hasSum).tsum_eq
  change (∑' r, (F r).re) = (∑' r, F r).re at h
  rw [← h]
  apply tsum_congr
  intro r
  unfold F horizontalSecondCenterPairing
  rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]

end PeriodicAcoustic.Class62

