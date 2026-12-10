import PeriodicAcoustic.Class65HorizontalParseval

/-! Absolute convergence for shifted physical horizontal-row pairings
summed over the vertical Fourier index. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65

open Class49.AnalyticStrip

theorem summable_horizontalRow_norm_sq_over_vertical (f : CellL2) (n q : ℤ) :
    Summable (fun r : ℤ => ‖horizontalFourierRow f n (r-q)‖ ^ 2) := by
  have hi : Function.Injective (fun r : ℤ => (n,r-q)) := by
    intro r s h
    have he := congrArg (fun p : ℤ × ℤ => p.2) h
    change r-q = s-q at he
    omega
  refine summable_of_sum_le (c := ‖f‖ ^ 2) (fun _ => sq_nonneg _) ?_
  intro K
  have h := (hasSum_horizontalFourierRow_norm_sq f).summable.sum_le_tsum
    (K.image (fun r : ℤ => (n,r-q))) (fun _ _ => sq_nonneg _)
  rw [(hasSum_horizontalFourierRow_norm_sq f).tsum_eq,
    Finset.sum_image (fun _ _ _ _ hEq => hi hEq)] at h
  exact h

/-- A bounded vertical coefficient times any fixed horizontal shift gives
an absolutely summable vertical pairing of two physical axial rows. -/
theorem summable_norm_horizontalVerticalPairing (f : CellL2) (n m h q : ℤ)
    (c : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ r, ‖c r‖ ≤ C) :
    Summable (fun r : ℤ => ‖inner ℂ (horizontalFourierRow f n r)
      (c r • horizontalShift h (horizontalFourierRow f m (r-q)))‖) := by
  let a (r : ℤ) := ‖horizontalFourierRow f n r‖
  let b (r : ℤ) := ‖horizontalFourierRow f m (r-q)‖
  have ha : Summable (fun r => a r ^ 2) := by
    simpa only [a, sub_zero] using summable_horizontalRow_norm_sq_over_vertical f n 0
  have hb : Summable (fun r => b r ^ 2) := summable_horizontalRow_norm_sq_over_vertical f m q
  have hs := (ha.add hb).mul_left (C/2)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  have ha0 : 0 ≤ a r := norm_nonneg _
  have hb0 : 0 ≤ b r := norm_nonneg _
  calc
    _ ≤ a r * (‖c r‖ * b r) := by
      refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [norm_smul, horizontalShift_norm]
    _ ≤ a r * (C * b r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc r) hb0) ha0
    _ ≤ (C/2) * (a r ^ 2 + b r ^ 2) := by
      have hp := mul_nonneg hC (sq_nonneg (a r-b r))
      linarith only [hp]

theorem summable_horizontalVerticalPairing (f : CellL2) (n m h q : ℤ)
    (c : ℤ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hc : ∀ r, ‖c r‖ ≤ C) :
    Summable (fun r : ℤ => inner ℂ (horizontalFourierRow f n r)
      (c r • horizontalShift h (horizontalFourierRow f m (r-q)))) :=
  (summable_norm_horizontalVerticalPairing f n m h q c hC hc).of_norm

/-- Regroup an absolutely convergent complex series by the exact
coefficient keys. Each key is summed before taking any modulus. -/
theorem tsum_eq_tsum_fiberwise {ι κ : Type*} (f : ι → ℂ) (g : ι → κ)
    (hf : Summable f) :
    (∑' k, ∑' i : {i : ι // g i = k}, f i) = ∑' i, f i := by
  let e := Equiv.sigmaFiberEquiv g
  apply HasSum.tsum_eq
  apply (e.hasSum_iff.mpr hf.hasSum).sigma
  intro k
  exact (hf.comp_injective Subtype.val_injective).hasSum

end PeriodicAcoustic.Class65

