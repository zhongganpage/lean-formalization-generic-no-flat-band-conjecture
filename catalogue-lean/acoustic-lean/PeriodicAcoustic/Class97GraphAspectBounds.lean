import PeriodicAcoustic.Class97GraphSliceShape
import PeriodicAcoustic.Class97GraphExampleDerivative

/-! A uniform small parameter range for the two distinct graph-slice shapes. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class97

open private oneGraphPolynomial_eq from PeriodicAcoustic.Class97GraphExampleDerivative

private theorem small_oneGraph_norm (r : ℝ) (x : Cell) :
    1-|r| ≤ ‖oneGraphPolynomial r x‖ ∧ ‖oneGraphPolynomial r x‖ ≤ 1+|r| := by
  let z := (r : ℂ) * fourier 1 (x 1)
  have hn : ‖z‖ = |r| := by
    simp [z, Complex.norm_real, fourier_apply, Circle.norm_coe]
  have he : oneGraphPolynomial r x = 1-z := oneGraphPolynomial_eq r x
  rw [he]
  constructor
  · have h := norm_add_le (1-z) z
    rw [sub_add_cancel, norm_one, hn] at h
    linarith
  · simpa only [norm_one, hn] using norm_sub_le (1 : ℂ) z

theorem oneGraph_phase_real_bounds (r : ℝ) (hr : |r| ≤ 1/20) (x : Cell) :
    let P := oneGraphPolynomial r x
    3/4 ≤ (conj P / P).re ∧ (conj P / P).re ≤ 1 := by
  let P := oneGraphPolynomial r x
  have hnorm := small_oneGraph_norm r x
  have hfloor : 19/20 ≤ ‖P‖ := by
    change 19/20 ≤ ‖oneGraphPolynomial r x‖
    linarith [hnorm.1]
  have hp : P ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiff : ‖P-1‖ = |r| := by
    change ‖oneGraphPolynomial r x-1‖ = _
    rw [oneGraphPolynomial_eq,
      show 1 - (r : ℂ) * fourier 1 (x 1) - 1 = -((r : ℂ) * fourier 1 (x 1)) by ring]
    simp [Complex.norm_real, fourier_apply, Circle.norm_coe]
  have hcn : ‖conj P-1‖ = |r| := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, hdiff]
  have hnum : ‖conj P - P‖ ≤ 2*|r| := by
    rw [show conj P-P = (conj P-1) + -(P-1) by ring]
    simpa only [norm_neg, hdiff, hcn, two_mul] using norm_add_le (conj P-1) (-(P-1))
  have hratio : ‖conj P / P - 1‖ ≤ 1/4 := by
    rw [show conj P / P - 1 = (conj P-P)/P by field_simp, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hp)).mpr
    linarith
  have hRe := (Complex.abs_re_le_norm (conj P / P - 1)).trans hratio
  rw [Complex.sub_re, Complex.one_re] at hRe
  have hUnit : ‖conj P / P‖ = 1 := by
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hp)]
  constructor
  · linarith [(abs_le.mp hRe).1]
  · exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq hUnit)

theorem oneGraph_slope_sq_le (r : ℝ) (hr : |r| ≤ 1/20) (x : Cell) :
    (realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x)^2 ≤ 1/16 := by
  have hr' : |r| < 1 := hr.trans_lt (by norm_num)
  rw [oneGraphHeight_derivative r hr' x]
  obtain ⟨h₁,h₂⟩ := small_oneGraph_norm r x
  let q := ‖oneGraphPolynomial r x‖^2
  have hnl : 19/20 ≤ ‖oneGraphPolynomial r x‖ := by linarith
  have hnu : ‖oneGraphPolynomial r x‖ ≤ 21/20 := by linarith
  have hql : (19/20)^2 ≤ q :=
    pow_le_pow_left₀ (by norm_num) hnl _
  have hqu : q ≤ (21/20)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnu _
  have hq : 0 < q := by nlinarith
  have hrr : r^2 ≤ (1/20)^2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr _
  have hLow : 3/4 ≤ (1-r^2)/q := (le_div_iff₀ hq).mpr (by nlinarith)
  have hHigh : (1-r^2)/q ≤ 5/4 := (div_le_iff₀ hq).mpr (by nlinarith [sq_nonneg r])
  change ((1-r^2)/q-1)^2 ≤ 1/16
  have h : |(1-r^2)/q-1| ≤ 1/4 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [sq_abs, show (1/4 : ℝ)^2 = 1/16 by norm_num] using
    (pow_le_pow_left₀ (abs_nonneg _) h 2)

theorem oneGraph_aspectSq_separated (r : ℝ) (hr : |r| ≤ 1/20) (x : Cell) :
    let P := oneGraphPolynomial r x
    let c := (conj P/P).re
    let d := realCoordinateDeriv 1 (fun y => 2 * argumentHalfGraph (oneGraphPolynomial r) y) x
    graphSliceAspectSq 4 (3+c) d < 7/5 ∧ 7/5 < graphSliceAspectSq 2 (3-c) d := by
  obtain ⟨hc, hc'⟩ := oneGraph_phase_real_bounds r hr x
  exact graphSliceAspectSq_separated _ _ hc hc' (oneGraph_slope_sq_le r hr x)

end PeriodicAcoustic.Class97
