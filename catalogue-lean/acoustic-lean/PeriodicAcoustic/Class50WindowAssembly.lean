import PeriodicAcoustic.Class50PhysicalParityAllocation
import PeriodicAcoustic.Class50AxialParityGraph
import PeriodicAcoustic.Class50TiltedParityForm
import PeriodicAcoustic.Class50FirstTransverseGap
import PeriodicAcoustic.Class50FreeTransverse
import PeriodicAcoustic.Class50ClosedWindowTransfer

/-! The tilted and transverse bounds assemble the exact closed Class 50
window from the physical first-harmonic allocation. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class50

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- Project a physical weak fibre vector onto the indicated axial parity. -/
def axialParityFormVector (p : ℤ) {k : Phase} (u : FormVector k) : FormVector k where
  val := axialParityL2 p u.val
  grad := fun j => axialParityL2 p (u.grad j)
  grad_coeff := by
    intro j n
    simp only [axialParityL2_coeff,u.grad_coeff]
    split_ifs <;> simp

private theorem axialParityFormVector_zeroAxialMean (p : ℤ) (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val) : ZeroAxialMean (axialParityFormVector p u).val := by
  intro n hn
  simp only [axialParityFormVector,axialParityL2_coeff,hm n hn]
  split <;> rfl

/-- The tilted reference form preserves the two parities because its
exact coupled harmonic shifts the axial index by two. -/
theorem tiltedReferenceForm_parity_split (u : FormVector sidePhase)
    (hm : ZeroAxialMean u.val) :
    tiltedReferenceForm (axialParityFormVector 0 u) + tiltedReferenceForm (axialParityFormVector 1 u) =
      tiltedReferenceForm u := by
  let row (v : FormVector sidePhase) (n : Index) : ℝ :=
    Real.pi ^ 2 * (tiltedDiagonal 0 (tiltedLabel n) (n 0) * ‖tiltedAmplitude v n‖ ^ 2 +
      2 * (49 / 25) * (conj (tiltedAmplitude v n) * tiltedAmplitude v (n - tiltedShift)).re)
  have hRows (v : FormVector sidePhase) (hv : ZeroAxialMean v.val) :
      HasSum (row v) (tiltedReferenceForm v) := by
    simpa only [row,zero_mul,sub_zero] using tiltedReference_shift_hasSum v hv 0
  have he := hRows (axialParityFormVector 0 u) (axialParityFormVector_zeroAxialMean 0 u hm)
  have ho := hRows (axialParityFormVector 1 u) (axialParityFormVector_zeroAxialMean 1 u hm)
  have hPair (n : Index) :
      row (axialParityFormVector 0 u) n+row (axialParityFormVector 1 u) n = row u n := by
    simp only [row,tiltedAmplitude,axialParityFormVector,axialParityL2_coeff,axialParity_sub_tiltedShift]
    rcases (show n 0 % 2 = 0 ∨ n 0 % 2 = 1 by omega) with hh | hh
    · simp only [ite_eq_left hh,ite_eq_right (show n 0 % 2 ≠ 1 by omega),mul_zero,map_zero,norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0),Complex.zero_re,add_zero]
    · simp only [ite_eq_left hh,ite_eq_right (show n 0 % 2 ≠ 0 by omega),mul_zero,map_zero,norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0),Complex.zero_re,add_zero,zero_add]
  exact ((he.add ho).congr_fun (fun n => (hPair n).symm)).unique (hRows u hm)

/-- The exact quantitative lower bounds on the two parities yield a
strict mean-zero gap at the source energy endpoint. -/
theorem strict_meanZero_sidePhase_gap_of_oddAllocation
    (hAlloc : ∀ u : FormVector sidePhase, ZeroAxialMean u.val →
      (∫ x : Cell, alpha2 x*‖u.grad 0 x‖^2) +
        Real.pi^2*(∫ x : Cell, oddRetainedPotential x*‖axialParityL2 1 u.val x‖^2) ≤
      ∫ x : Cell, alpha x*‖u.grad 0 x‖^2)
    (u : FormVector sidePhase) (hm : ZeroAxialMean u.val) (hu : u.val ≠ 0) :
    ((779/200 : ℝ)*Real.pi^2)*‖u.val‖^2 < (weakForm tensor.field u u).re := by
  let v := axialParityFormVector 0 u
  let w := axialParityFormVector 1 u
  let C : ℝ := (779/200+1/2000)*Real.pi^2
  have hev := tiltedReferenceForm_lower_of_parity v (axialParityFormVector_zeroAxialMean 0 u hm) false
        (fun n hn => by
      change n 0 % 2 ≠ 0 at hn
      change mFourierCoeff (axialParityL2 0 u.val) n = 0
      rw [axialParityL2_coeff,ite_eq_right hn])
  have how := tiltedReferenceForm_lower_of_parity w (axialParityFormVector_zeroAxialMean 1 u hm) true
        (fun n hn => by
      change n 0 % 2 ≠ 1 at hn
      change mFourierCoeff (axialParityL2 1 u.val) n = 0
      rw [axialParityL2_coeff,ite_eq_right hn])
  simp only [Bool.false_eq_true,ite_false] at hev
  simp only [ite_true] at how
  have hv := firstTransverse_free_lower sidePhase rfl v
  have hw := firstTransverse_oddRetained_lower sidePhase rfl w
  have hEv : C*‖v.val‖^2 ≤ tiltedReferenceForm v+‖v.grad 1‖^2 := by
    dsimp only [C]
    nlinarith only [hev,hv,mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖v.val‖)]
  have hOw : C*‖w.val‖^2 ≤ tiltedReferenceForm w+‖w.grad 1‖^2+
      Real.pi^2*(∫ x : Cell, oddRetainedPotential x*‖w.val x‖^2) := by
    dsimp only [C]
    nlinarith only [how,hw,mul_nonneg (sq_nonneg Real.pi) (sq_nonneg ‖w.val‖)]
  have hV : ‖u.val‖^2 = ‖v.val‖^2+‖w.val‖^2 := axialParityL2_norm_sq u.val
  have hG : ‖u.grad 1‖^2 = ‖v.grad 1‖^2+‖w.grad 1‖^2 := axialParityL2_norm_sq (u.grad 1)
  have hSplit : tiltedReferenceForm v+tiltedReferenceForm w = tiltedReferenceForm u :=
    tiltedReferenceForm_parity_split u hm
  have hA := hAlloc u hm
  change (∫ x : Cell, alpha2 x*‖u.grad 0 x‖^2) +
      Real.pi^2*(∫ x : Cell, oddRetainedPotential x*‖w.val x‖^2) ≤
    ∫ x : Cell, alpha x*‖u.grad 0 x‖^2 at hA
  have hTop : C*‖u.val‖^2 ≤ (weakForm tensor.field u u).re := by
    rw [hV,mul_add,diagonal_energy]
    apply (add_le_add hEv hOw).trans
    have hU : tiltedReferenceForm u =
        (∫ x : Cell, alpha2 x*‖u.grad 0 x‖^2)+‖u.grad 2‖^2 := rfl
    linarith only [hSplit,hU,hG,hA]
  apply (mul_lt_mul_of_pos_right _ (sq_pos_of_pos (norm_pos_iff.mpr hu))).trans_le hTop
  dsimp only [C]
  nlinarith only [sq_pos_of_pos Real.pi_pos]

set_option maxHeartbeats 1600000 in
/-- At the literal Class 49 coefficients and transverse strength, every
energy in the closed source Class 50 window is omitted at a real phase. -/
theorem noFlatOn_original_window :
    NoFlatOn tensor.field (Icc 0 ((779/200 : ℝ)*Real.pi^2)) := by
  have hAlloc (u : FormVector sidePhase) (_hm : ZeroAxialMean u.val) :
      (∫ x : Cell, alpha2 x*‖u.grad 0 x‖^2) +
        Real.pi^2*(∫ x : Cell, oddRetainedPotential x*‖axialParityL2 1 u.val x‖^2) ≤
      ∫ x : Cell, alpha x*‖u.grad 0 x‖^2 := by
    rw [add_comm]
    exact le_sub_iff_add_le.mp (firstHarmonic_oddPotential_physical u)
  exact noFlatOn_Class50_window_of_meanZero_gap (strict_meanZero_sidePhase_gap_of_oddAllocation hAlloc)

end PeriodicAcoustic.Class50
