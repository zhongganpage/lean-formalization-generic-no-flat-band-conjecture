import PeriodicAcoustic.Class65HorizontalKernel
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Parseval for the physical horizontal row magnitudes used in the
Class 65 signed quadratic estimates. -/

noncomputable section

open UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class65

attribute [local instance] circleHaarMeasureSpace

/-- Reindex three Fourier labels into one horizontal fiber index and its
axial-vertical label. -/
def horizontalRowIndexEquiv : ((ℤ × ℤ) × ℤ) ≃ Index where
  toFun p := Class49.g p.1.1 p.2 p.1.2
  invFun n := ((n 0,n 2),n 1)
  left_inv := by rintro ⟨⟨i,j⟩,m⟩; rfl
  right_inv := by
    intro n
    funext j
    fin_cases j <;> rfl

theorem horizontalFourierRow_norm_sq (f : CellL2) (n r : ℤ) :
    ‖horizontalFourierRow f n r‖^2 = ∑' m : ℤ, ‖mFourierCoeff f (Class49.g n m r)‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, horizontalFourierRow_apply] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (horizontalFourierRow f n r)

/-- The row magnitudes constitute an exact square-summable profile with
the physical mass of the original Fourier vector. -/
theorem hasSum_horizontalFourierRow_norm_sq (f : CellL2) :
    HasSum (fun q : ℤ × ℤ => ‖horizontalFourierRow f q.1 q.2‖^2) (‖f‖^2) := by
  let c : (ℤ × ℤ) × ℤ → ℝ := fun q =>
    ‖mFourierCoeff f (Class49.g q.1.1 q.2 q.1.2)‖^2
  have hf : HasSum (fun n : Index => ‖mFourierCoeff f n‖^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, mFourierBasis_repr,
      LinearIsometryEquiv.norm_map] using lp.hasSum_norm
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((mFourierBasis (d := Fin 3)).repr f)
  have hc : HasSum c (‖f‖^2) := horizontalRowIndexEquiv.hasSum_iff.mpr hf
  have hcSum := (summable_prod_of_nonneg (f := c) (fun q => sq_nonneg _)).mp hc.summable
  have htotal := hc.tsum_eq
  rw [hc.summable.tsum_prod] at htotal
  have hs := hcSum.2.hasSum
  rw [htotal] at hs
  simpa only [c, ← horizontalFourierRow_norm_sq] using hs

theorem eq_zero_of_horizontalFourierRow_eq_zero (f : CellL2)
    (hf : ∀ n r : ℤ, horizontalFourierRow f n r = 0) : f = 0 := by
  have h := (hasSum_horizontalFourierRow_norm_sq f).tsum_eq
  simp only [hf, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), tsum_zero] at h
  exact norm_eq_zero.mp (by nlinarith only [h])

end PeriodicAcoustic.Class65
