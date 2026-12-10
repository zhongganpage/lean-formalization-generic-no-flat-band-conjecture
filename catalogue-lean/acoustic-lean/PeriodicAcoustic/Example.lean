import PeriodicAcoustic.TrigWindow
import Mathlib.Tactic.FinCases

/-! A literal variable conductivity. Its first diagonal entry is
2 + Re χ_(1,0,0); the other two entries are 2. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Example

def axialFrequency : Index := fun j => if j = 0 then 1 else 0

def axialWave : TrigTensor where
  frequencies := {axialFrequency}
  background i j := if i = j then 2 else 0
  amplitude _ i j := if i = 0 ∧ j = 0 then 1/2 else 0
  background_symm i j := by simp [eq_comm]
  amplitude_symm _ _ i j := by simp [and_comm]

theorem axialWave_floor : RealElliptic axialWave.field 1 := by
  intro x v
  have hnorm : ‖mFourier axialFrequency x‖ ≤ 1 :=
    (mFourier axialFrequency).norm_coe_le_norm x |>.trans_eq mFourier_norm
  have hr : -1 ≤ (mFourier axialFrequency x).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
  simp [axialWave, TrigTensor.field, Fin.sum_univ_three, Complex.mul_re]
  nlinarith [mul_nonneg (show 0 ≤ 1 + (mFourier axialFrequency x).re by linarith)
    (sq_nonneg (v 0)), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem axialWave_low : NoFlatOn axialWave.field (Set.Ico 0 (4 * Real.pi ^ 2)) := by
  simpa using axialWave.noFlatOn_low 1 zero_lt_one axialWave_floor

end PeriodicAcoustic.Example
