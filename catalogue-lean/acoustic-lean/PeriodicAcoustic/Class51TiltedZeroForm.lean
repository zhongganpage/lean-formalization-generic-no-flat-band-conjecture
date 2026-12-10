import PeriodicAcoustic.Class51TiltedComparisonForm

/-! The improved single-bond penalty in the odd zero-label tilted form. -/

noncomputable section

open UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class51

open Class49 Class50

attribute [local instance] circleHaarMeasureSpace

/-- The difference of the two weighted endpoints of the unique central
bond, for one first-transverse Fourier label. -/
def oddZeroBondObservation (u : FormVector sidePhase) (m : ℤ) : ℂ :=
  tiltedAmplitude u (g 1 m 0)-tiltedAmplitude u (g (-1) m (-1))

theorem oddZeroBondObservation_eq_coeff_sum (u : FormVector sidePhase) (m : ℤ) :
    oddZeroBondObservation u m =
      mFourierCoeff u.val (g 1 m 0)+mFourierCoeff u.val (g (-1) m (-1)) := by
  simp [oddZeroBondObservation, tiltedAmplitude, g]

private theorem central_shift (m : ℤ) : g 1 m 0-tiltedShift = g (-1) m (-1) := by
  funext i
  fin_cases i <;> simp [g, tiltedShift, Pi.sub_apply]

private theorem central_index {n : Index} (hn : n 0 = 1) (hw : tiltedLabel n = 0) :
    g 1 (n 1) 0 = n := by
  have hz : n 2 = 0 := by unfold tiltedLabel at hw; omega
  funext i
  fin_cases i
  · exact hn.symm
  · rfl
  · exact hz.symm

private def centralRows : Set Index := {n | n 0 = 1 ∧ tiltedLabel n = 0}

private def centralRowsEquiv : ℤ ≃ centralRows where
  toFun m := ⟨g 1 m 0, by
    change (1 : ℤ) = 1 ∧ (2*0-1+1 : ℤ) = 0
    norm_num⟩
  invFun n := n.1 1
  left_inv _ := rfl
  right_inv n := Subtype.ext (central_index n.2.1 n.2.2)

private theorem centralRowsEquiv_val (m : ℤ) : (centralRowsEquiv m).1 = g 1 m 0 := rfl

/-- The same squared central-pair coefficients summed over all indices
with a mask or indexed by their free first-transverse label. -/
theorem centralPairCoeff_tsum (c : Index → ℂ) :
    (∑' n : Index, if n 0 = 1 ∧ n 2 = 0 then
      ‖c n+c (n-tiltedShift)‖^2 else 0) =
      ∑' m : ℤ, ‖c (g 1 m 0)+c (g (-1) m (-1))‖^2 := by
  have hMem (n : Index) : n ∈ centralRows ↔ n 0 = 1 ∧ n 2 = 0 := by
    change n 0 = 1 ∧ tiltedLabel n = 0 ↔ n 0 = 1 ∧ n 2 = 0
    unfold tiltedLabel
    omega
  let q (n : Index) := ‖c n+c (n-tiltedShift)‖^2
  calc
    _ = ∑' n : centralRows, q n := by
      simpa only [Set.indicator, hMem, q] using (tsum_subtype centralRows q).symm
    _ = _ := by
      symm
      simpa only [q, centralRowsEquiv_val, central_shift] using
        centralRowsEquiv.tsum_eq (fun n : centralRows => q n)

/-- Reindex the physical tilted penalty by the masked full lattice. -/
theorem oddZeroBondObservation_tsum_eq_index (u : FormVector sidePhase) :
    (∑' m : ℤ, ‖oddZeroBondObservation u m‖^2) =
      ∑' n : Index, if n 0 = 1 ∧ n 2 = 0 then
        ‖mFourierCoeff u.val n+mFourierCoeff u.val (n-tiltedShift)‖^2 else 0 := by
  simpa only [oddZeroBondObservation_eq_coeff_sum] using
    (centralPairCoeff_tsum (mFourierCoeff u.val)).symm

private def oddZeroRowPenalty (u : FormVector sidePhase) (n : Index) : ℝ :=
  if n 0 = 1 ∧ tiltedLabel n = 0 then
    (27/25)*‖tiltedAmplitude u n-tiltedAmplitude u (n-tiltedShift)‖^2 else 0

private theorem sub_norm_sq_bound (a b : ℂ) : ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  linarith only [parallelogram_law_with_norm ℂ a b, sq_nonneg ‖a+b‖]

private theorem central_bond_penalty (a b : ℂ) :
    -(2*tiltedCoupling)*(conj a*b).re ≤
      (-(1/5 : ℝ))*‖b‖^2+(-(1/5 : ℝ))*‖a‖^2+(27/25)*‖a-b‖^2 := by
  have hc := oddZero_bond_compensation a b
  have hd := sub_norm_sq_bound a b
  norm_num [tiltedCoupling] at hc ⊢
  linarith only [hc, hd]

private theorem oddZeroRowPenalty_summable (u : FormVector sidePhase) :
    Summable (oddZeroRowPenalty u) := by
  let v := tiltedAmplitude u
  have hAmp : Summable (fun n : Index => ‖v n‖^2) := amplitude_sq_summable u
  have hShift : Summable (fun n : Index => ‖v (n-tiltedShift)‖^2) := by
    apply hAmp.comp_injective
    intro a b h
    exact sub_left_inj.mp h
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((hAmp.add hShift).mul_left (54/25 : ℝ))
  · unfold oddZeroRowPenalty
    split <;> positivity
  · unfold oddZeroRowPenalty
    split
    · exact (mul_le_mul_of_nonneg_left (sub_norm_sq_bound _ _) (by norm_num : (0 : ℝ) ≤ 27/25)).trans_eq
        (by ring)
    · positivity

private theorem oddZeroRowPenalty_sum (u : FormVector sidePhase) :
    HasSum (oddZeroRowPenalty u) ((27/25 : ℝ)*(∑' m : ℤ, ‖oddZeroBondObservation u m‖^2)) := by
  have h := (oddZeroRowPenalty_summable u).hasSum
  convert h using 1
  symm
  rw [← tsum_mul_left]
  let q (n : Index) : ℝ := (27/25)*‖tiltedAmplitude u n-tiltedAmplitude u (n-tiltedShift)‖^2
  calc
    (∑' n : Index, oddZeroRowPenalty u n) = ∑' n : centralRows, q n := by
      rw [tsum_subtype]
      apply tsum_congr
      intro n
      by_cases hn : n 0 = 1 ∧ tiltedLabel n = 0 <;>
        simp [oddZeroRowPenalty, centralRows, q, hn]
    _ = ∑' m : ℤ, (27/25 : ℝ)*‖oddZeroBondObservation u m‖^2 := by
      symm
      simpa only [centralRowsEquiv_val, q, central_shift, oddZeroBondObservation] using
        centralRowsEquiv.tsum_eq (fun n : centralRows => q n)

/-- The zero-label tilted form has lower floor 4 with the exact penalty
27/25 times the mass of the unnormalized central pair sum. -/
theorem tiltedReference_lower_odd_zero_with_bond_penalty (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, tiltedLabel n ≠ 0 → mFourierCoeff u.val n = 0) :
    (4*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u+
      (27/25 : ℝ)*Real.pi^2*(∑' m : ℤ, ‖oddZeroBondObservation u m‖^2) := by
  let out (n : Index) : ℝ := if n 0 = -1 then -(1/5) else oddZeroTiltedEdge (n 0)
  let inc (n : Index) : ℝ := if n 0 = -1 then -(1/5) else
    tiltedCoupling^2/oddZeroTiltedEdge (n 0)
  have h := tiltedReferenceForm_lower_of_penalized_rowCharges u hm 4 out inc
    (fun n => ?_) (oddZeroRowPenalty u) _ (oddZeroRowPenalty_sum u) (fun n => ?_) (fun n => ?_)
  · convert h using 1
    ring
  · dsimp only [out]
    split
    · norm_num
    · have h := oddZeroTiltedEdge_bounds (n 0)
      exact (abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1/4).trans h.1)).trans_le h.2
  · by_cases hw : tiltedLabel n = 0
    · have hPar : n 0 % 2 = 1 := by unfold tiltedLabel at hw; omega
      have hSub : (n-tiltedShift) 0 = n 0-2 := rfl
      have hIff : n 0-2 = -1 ↔ n 0 = 1 := by omega
      have hdiag : out n+inc (n-tiltedShift) ≤ tiltedDiagonal 4 (tiltedLabel n) (n 0) := by
        simp only [out, inc, hSub, hIff, hw]
        by_cases hm₁ : n 0 = -1
        · rw [hm₁]
          norm_num [oddZeroTiltedEdge, tiltedDiagonal, tiltedCoupling]
        by_cases hp₁ : n 0 = 1
        · rw [hp₁]
          norm_num [oddZeroTiltedEdge, tiltedDiagonal, tiltedCoupling]
        have h := oddZero_compensated_row_strict (n 0) hPar
        simp only [hm₁, hp₁, ite_false, or_self, add_zero] at h ⊢
        exact h.le
      exact mul_le_mul_of_nonneg_right hdiag (sq_nonneg _)
    · simp [tiltedAmplitude, hSupp n hw]
  · have hSub : (n-tiltedShift) 0 = n 0-2 := rfl
    by_cases hn : (n-tiltedShift) 0 = -1
    · have hn' : n 0 = 1 := by omega
      by_cases hw : tiltedLabel n = 0
      · simpa only [out, inc, hn, ite_true, oddZeroRowPenalty, hn', hw, and_self] using
          central_bond_penalty (tiltedAmplitude u n) (tiltedAmplitude u (n-tiltedShift))
      · have hp : tiltedLabel (n-tiltedShift) ≠ 0 := by rwa [tiltedLabel_sub_shift]
        simp [out, inc, hn, tiltedAmplitude, hSupp n hw, hSupp (n-tiltedShift) hp, oddZeroRowPenalty, hw]
    · have hn' : n 0 ≠ 1 := by omega
      simp only [out, inc, hn, hn', oddZeroRowPenalty, ite_false, false_and, add_zero]
      apply tiltedYoung_edge
      exact (by norm_num : (0 : ℝ) < 1/4).trans_le (oddZeroTiltedEdge_bounds _).1

theorem tiltedReference_lower_odd_zero_of_bond (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val)
    (hSupp : ∀ n : Index, tiltedLabel n ≠ 0 → mFourierCoeff u.val n = 0)
    (hObs : ∀ m, oddZeroBondObservation u m = 0) :
    (4*Real.pi^2)*‖u.val‖^2 ≤ tiltedReferenceForm u := by
  simpa [hObs] using tiltedReference_lower_odd_zero_with_bond_penalty u hm hSupp

end PeriodicAcoustic.Class51
