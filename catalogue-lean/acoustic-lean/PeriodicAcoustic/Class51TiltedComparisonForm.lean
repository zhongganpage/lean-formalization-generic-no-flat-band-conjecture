import PeriodicAcoustic.Class51TiltedComparisonRows

/-! The Class 51 row bounds summed over the physical Fourier lattice. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

theorem amplitude_sq_summable (u : FormVector sidePhase) :
    Summable (fun n : Index => ‖tiltedAmplitude u n‖^2) := by
  have hgrad (n : Index) :
      ‖mFourierCoeff (u.grad 0) n‖^2 = (4*Real.pi^2)*‖tiltedAmplitude u n‖^2 := by
    rw [u.grad_coeff]
    simp only [momentum, sidePhase, Matrix.cons_val_zero, add_zero, tiltedAmplitude, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hp : 0 < 4*Real.pi^2 := by positivity
  refine (((Transverse.sq_sum (u.grad 0)).summable.mul_left (4*Real.pi^2)⁻¹).congr ?_)
  intro n
  rw [hgrad, ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

theorem tiltedYoung_edge {p : ℝ} (hp : 0 < p) (a b : ℂ) :
    -(2*tiltedCoupling)*(conj a*b).re ≤ p*‖b‖^2+(tiltedCoupling^2/p)*‖a‖^2 := by
  have h := neg_le_neg (abs_le.mp (Complex.abs_re_le_norm (conj a*b))).1
  rw [norm_mul, Complex.norm_conj] at h
  have hMul := mul_le_mul_of_nonneg_left h (by norm_num [tiltedCoupling] :
    0 ≤ 2*tiltedCoupling)
  have hSq := sq_nonneg (p*‖b‖-tiltedCoupling*‖a‖)
  have hYoung : 2*tiltedCoupling*(‖a‖*‖b‖) ≤ p*‖b‖^2+(tiltedCoupling^2/p)*‖a‖^2 := by
    field_simp [hp.ne']
    nlinarith only [hSq]
  linarith only [hMul, hYoung]

/-- A bounded outgoing allocation telescopes on the full lattice. Incoming
and outgoing costs may be signed, allowing a positive constrained bond to
be transferred to its two endpoint diagonals. -/
theorem tiltedReferenceForm_lower_of_penalized_rowCharges (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val) (L : ℝ) (outgoing incoming : Index → ℝ)
    (hBound : ∀ n, |outgoing n| ≤ 16)
    (penalty : Index → ℝ) (P : ℝ) (hPenalty : HasSum penalty P)
    (hDiagonal : ∀ n,
      (outgoing n+incoming (n-tiltedShift))*‖tiltedAmplitude u n‖^2 ≤
        tiltedDiagonal L (tiltedLabel n) (n 0)*‖tiltedAmplitude u n‖^2)
    (hEdge : ∀ n,
      -(2*tiltedCoupling)*(conj (tiltedAmplitude u n)*tiltedAmplitude u (n-tiltedShift)).re ≤
        outgoing (n-tiltedShift)*‖tiltedAmplitude u (n-tiltedShift)‖^2+
          incoming (n-tiltedShift)*‖tiltedAmplitude u n‖^2+penalty n) :
    (L*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u+Real.pi^2*P := by
  let v := tiltedAmplitude u
  let charge (n : Index) := outgoing n*‖v n‖^2
  have hCharge : Summable charge := Summable.of_norm_bounded
    ((amplitude_sq_summable u).mul_left 16) (fun n => by
      simp only [charge, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
      exact mul_le_mul_of_nonneg_right (hBound n) (sq_nonneg _))
  have hShift : HasSum (fun n : Index => charge (n-tiltedShift)) (∑' n, charge n) := by
    have h := (Equiv.addRight (-tiltedShift)).hasSum_iff.mpr hCharge.hasSum
    change HasSum (fun n : Index => charge (n + -tiltedShift)) (∑' n, charge n) at h
    simpa only [sub_eq_add_neg] using h
  have hTel : HasSum (fun n : Index => Real.pi^2*(charge n-charge (n-tiltedShift))) 0 := by
    simpa only [sub_self, mul_zero] using (hCharge.hasSum.sub hShift).mul_left (Real.pi^2)
  have hRef := (tiltedReference_shift_hasSum u hm L).add (hPenalty.mul_left (Real.pi^2))
  have hLe := hTel.summable.tsum_le_tsum (fun n => ?_) hRef.summable
  · rw [hTel.tsum_eq, hRef.tsum_eq] at hLe
    linarith only [hLe]
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hD := hDiagonal n
    have hB := hEdge n
    change charge n-charge (n-tiltedShift) ≤
      tiltedDiagonal L (tiltedLabel n) (n 0)*‖v n‖^2+
        2*tiltedCoupling*(conj (v n)*v (n-tiltedShift)).re+penalty n
    simp only [charge, v]
    simp only [add_mul] at hD
    linarith only [hB, hD]

theorem tiltedReferenceForm_lower_of_rowCharges (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val) (L : ℝ) (outgoing incoming : Index → ℝ)
    (hBound : ∀ n, |outgoing n| ≤ 16)
    (hDiagonal : ∀ n,
      (outgoing n+incoming (n-tiltedShift))*‖tiltedAmplitude u n‖^2 ≤
        tiltedDiagonal L (tiltedLabel n) (n 0)*‖tiltedAmplitude u n‖^2)
    (hEdge : ∀ n,
      -(2*tiltedCoupling)*(conj (tiltedAmplitude u n)*tiltedAmplitude u (n-tiltedShift)).re ≤
        outgoing (n-tiltedShift)*‖tiltedAmplitude u (n-tiltedShift)‖^2+
          incoming (n-tiltedShift)*‖tiltedAmplitude u n‖^2) :
    (L*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u := by
  simpa only [mul_zero, add_zero] using tiltedReferenceForm_lower_of_penalized_rowCharges
    u hm L outgoing incoming hBound (fun _ => 0) 0 (hasSum_zero) hDiagonal
    (fun n => by simpa only [add_zero] using hEdge n)

/-- Whole-form 76/25 bound on the odd sector with zero conserved label
excluded, with no truncation in the free first-transverse label. -/
theorem tiltedReference_lower_odd_nonzero (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, n 0 % 2 ≠ 1 ∨ tiltedLabel n = 0 → mFourierCoeff u.val n = 0) :
    ((76/25 : ℝ)*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u := by
  let e (n : Index) := oddNonzeroTiltedEdge (tiltedLabel n) (n 0)
  refine tiltedReferenceForm_lower_of_rowCharges u hm (76/25) e
    (fun n => tiltedCoupling^2/e n) (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · have h := oddNonzeroTiltedEdge_bounds (tiltedLabel n) (n 0)
    exact (abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans h.1)).trans_le h.2
  · by_cases hs : n 0 % 2 ≠ 1 ∨ tiltedLabel n = 0
    · simp [tiltedAmplitude, hSupp n hs]
    have hPar : n 0 % 2 = 1 := by omega
    have hw : tiltedLabel n % 2 = 0 := by unfold tiltedLabel; omega
    have h := oddNonzero_row_le (tiltedLabel n) (n 0) hw (by omega) hPar
    have hSub : (n-tiltedShift) 0 = n 0-2 := rfl
    dsimp only [e]
    rw [tiltedLabel_sub_shift, hSub]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  · apply tiltedYoung_edge
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le (oddNonzeroTiltedEdge_bounds _ _).1

/-- Whole-form lower bound 4 on the mean-zero even sector. -/
theorem tiltedReference_lower_even (u : FormVector sidePhase) (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, n 0 % 2 ≠ 0 → mFourierCoeff u.val n = 0) :
    (4*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u := by
  let e (n : Index) := evenComparisonTiltedEdge (tiltedLabel n) (n 0)
  let skip (n : Index) := n 0 = 0 ∨ n 0+2 = 0
  let out (n : Index) : ℝ := if skip n then 0 else e n
  let inc (n : Index) : ℝ := if skip n then 0 else tiltedCoupling^2/e n
  refine tiltedReferenceForm_lower_of_rowCharges u hm 4 out inc
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · dsimp only [out]
    split
    · norm_num
    · have h := evenComparisonTiltedEdge_bounds (tiltedLabel n) (n 0)
      exact (abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans h.1)).trans_le h.2
  · by_cases hz : n 0 = 0
    · simp [tiltedAmplitude, hz]
    by_cases hp : n 0 % 2 = 0
    · have hw : tiltedLabel n % 2 = 1 := by unfold tiltedLabel; omega
      have hSub : (n-tiltedShift) 0 = n 0-2 := rfl
      have ho : skip n ↔ n 0+2 = 0 := by simp [skip, hz]
      have hi : skip (n-tiltedShift) ↔ n 0-2 = 0 := by
        simp only [skip, hSub]
        omega
      simp only [out, inc, ho, hi, e, hSub, tiltedLabel_sub_shift]
      exact mul_le_mul_of_nonneg_right (evenComparison_row_le (tiltedLabel n) (n 0) hw hp hz)
        (sq_nonneg _)
    · simp [tiltedAmplitude, hSupp n hp]
  · have hSub : (n-tiltedShift) 0 = n 0-2 := rfl
    by_cases h : skip (n-tiltedShift)
    · simp only [skip, hSub] at h
      rcases h with hPrev | hCur
      · simp [out, inc, skip, hSub, hPrev, tiltedAmplitude]
      · have hz : n 0 = 0 := by omega
        simp [out, inc, skip, hSub, tiltedAmplitude, hz]
    · simp only [out, inc, h, ite_false]
      apply tiltedYoung_edge
      exact (by norm_num : (0 : ℝ) < 1/4).trans_le (evenComparisonTiltedEdge_bounds _ _).1

end PeriodicAcoustic.Class51
