import PeriodicAcoustic.Class50TiltedParity

/-! The rowwise certificates give the tilted parity bounds on the whole
physical form domain by Parseval and cancellation of the oriented charges. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

private theorem tiltedAmplitude_sq_summable (u : FormVector sidePhase) :
    Summable (fun n : Index => ‖tiltedAmplitude u n‖ ^ 2) := by
  have hgrad (n : Index) :
      ‖mFourierCoeff (u.grad 0) n‖ ^ 2 = (4 * Real.pi ^ 2) * ‖tiltedAmplitude u n‖ ^ 2 := by
    rw [u.grad_coeff]
    simp only [momentum, sidePhase, Matrix.cons_val_zero, add_zero, tiltedAmplitude, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hpos : 0 < 4 * Real.pi ^ 2 := by positivity
  have hs := (Transverse.sq_sum (u.grad 0)).mul_left (4 * Real.pi ^ 2)⁻¹
  apply (hs.congr_fun ?_).summable
  intro n
  rw [hgrad, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem tilted_edge_young {c : ℝ} (hc : 0 < c) (u v : ℂ) :
    -(2 * tiltedCoupling) * (conj u * v).re ≤
      c * ‖v‖ ^ 2 + (tiltedCoupling ^ 2 / c) * ‖u‖ ^ 2 := by
  have hb : 0 ≤ tiltedCoupling := by norm_num [tiltedCoupling]
  have hre := neg_le_neg (abs_le.mp (Complex.abs_re_le_norm (conj u * v))).1
  have hbound : -(2 * tiltedCoupling) * (conj u * v).re ≤
      2 * tiltedCoupling * (‖u‖ * ‖v‖) := by
    rw [norm_mul, Complex.norm_conj] at hre
    linarith only [mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * tiltedCoupling)]
  refine hbound.trans ?_
  have h := sq_nonneg (c * ‖v‖ - tiltedCoupling * ‖u‖)
  field_simp [hc.ne']
  nlinarith only [h]

/-- The physical tilted reference form is at least (81pi^2/40) on
the odd sector and at least (7pi^2/2) on the mean-zero even sector. -/
theorem tiltedReferenceForm_lower_of_parity (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (odd : Bool) (hsupp : ∀ n : Index, n 0 % 2 ≠ (if odd then 1 else 0) →
      mFourierCoeff u.val n = 0) :
    Real.pi ^ 2 * (if odd then 81 / 40 else 7 / 2) * ‖u.val‖ ^ 2 ≤ tiltedReferenceForm u := by
  let L : ℝ := if odd then 81 / 40 else 7 / 2
  let v := tiltedAmplitude u
  let edge (n : Index) : ℝ :=
    if odd then oddTiltedEdge (tiltedLabel n) (n 0) else evenTiltedEdge (tiltedLabel n) (n 0)
  let charge (n : Index) : ℝ := edge n * ‖v n‖ ^ 2
  have hedge (n : Index) : 1 / 4 ≤ edge n ∧ edge n ≤ 4 := by
    cases odd with
    | false => exact evenTiltedEdge_bounds (tiltedLabel n) (n 0)
    | true => exact oddTiltedEdge_bounds (tiltedLabel n) (n 0)
  have hcharge : Summable charge := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (le_trans (by norm_num) (hedge n).1) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hedge n).2 (sq_nonneg _))
    ((tiltedAmplitude_sq_summable u).mul_left 4)
  have hshift : HasSum (fun n : Index => charge (n - tiltedShift)) (∑' n, charge n) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (Equiv.addRight (-tiltedShift)).hasSum_iff.mpr hcharge.hasSum
  have htel : HasSum (fun n : Index => Real.pi ^ 2 * (charge n - charge (n - tiltedShift))) 0 := by
    simpa only [sub_self, mul_zero] using (hcharge.hasSum.sub hshift).mul_left (Real.pi ^ 2)
  have hdiag (n : Index) :
      charge n + (tiltedCoupling ^ 2 / edge (n - tiltedShift)) * ‖v n‖ ^ 2 ≤
        tiltedDiagonal L (tiltedLabel n) (n 0) * ‖v n‖ ^ 2 := by
    by_cases hn : n 0 = 0
    · simp [charge, v, tiltedAmplitude, hn]
    by_cases hpar : n 0 % 2 = (if odd then 1 else 0)
    · have hrows :
          edge n + tiltedCoupling ^ 2 / edge (n - tiltedShift) ≤
            tiltedDiagonal L (tiltedLabel n) (n 0) := by
        have hax : (n - tiltedShift) 0 = n 0 - 2 := rfl
        dsimp only [edge, L]
        rw [tiltedLabel_sub_shift, hax]
        cases odd with
        | false =>
          have hnpar : n 0 % 2 = 0 := by simpa using hpar
          have hw : tiltedLabel n % 2 = 1 := by unfold tiltedLabel; omega
          exact evenTiltedRow_le (tiltedLabel n) (n 0) hw hnpar hn
        | true =>
          have hnpar : n 0 % 2 = 1 := by simpa using hpar
          have hw : tiltedLabel n % 2 = 0 := by unfold tiltedLabel; omega
          exact oddTiltedRow_le (tiltedLabel n) (n 0) hw hnpar
      dsimp only [charge]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hrows (sq_nonneg _)
    · simp [charge, v, tiltedAmplitude, hsupp n hpar]
  have href := tiltedReference_shift_hasSum u hm L
  have hle := htel.summable.tsum_le_tsum (fun n => ?_) href.summable
  · rw [htel.tsum_eq, href.tsum_eq] at hle
    rw [mul_comm (Real.pi ^ 2)]
    exact sub_nonneg.mp hle
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hpos : 0 < edge (n - tiltedShift) := lt_of_lt_of_le (by norm_num) (hedge _).1
    have hy := tilted_edge_young hpos (v n) (v (n - tiltedShift))
    change -(2 * tiltedCoupling) * (conj (v n) * v (n - tiltedShift)).re ≤
      charge (n - tiltedShift) + (tiltedCoupling ^ 2 / edge (n - tiltedShift)) * ‖v n‖ ^ 2 at hy
    change charge n - charge (n - tiltedShift) ≤
      tiltedDiagonal L (tiltedLabel n) (n 0) * ‖v n‖ ^ 2 +
        2 * tiltedCoupling * (conj (v n) * v (n - tiltedShift)).re
    linarith only [hdiag n, hy]

end PeriodicAcoustic.Class50
