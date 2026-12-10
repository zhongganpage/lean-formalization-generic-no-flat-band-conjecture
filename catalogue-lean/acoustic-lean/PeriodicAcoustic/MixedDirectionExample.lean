import PeriodicAcoustic.DirectionNoFlat

/-! A literal nonconstant conductivity with mixed entries covered at every energy. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.MixedDirectionExample

def e₁ : Index := fun j => if j = 0 then 1 else 0
def e₂ : Index := fun j => if j = 1 then 1 else 0

/-- The only varying entries are A₁₂=A₂₁=(1/4)cos(2π x₂). -/
def tensor : TrigTensor where
  frequencies := {e₂}
  background i j := if i = j then 2 else 0
  amplitude _ i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1/8 else 0
  background_symm i j := by simp [eq_comm]
  amplitude_symm _ _ i j := by simp [and_comm, or_comm]

theorem elliptic : RealElliptic tensor.field (7/4) := by
  intro x v
  let c := (mFourier e₂ x).re
  have hc : |c| ≤ 1 := (Complex.abs_re_le_norm _).trans
    ((mFourier e₂).norm_coe_le_norm x |>.trans_eq mFourier_norm)
  have hprod : |c * v 0 * v 1| ≤ |v 0| * |v 1| := by
    rw [abs_mul, abs_mul]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  have hcross : 2 * (|v 0| * |v 1|) ≤ v 0 ^ 2 + v 1 ^ 2 := by
    nlinarith only [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  simp [tensor, TrigTensor.field, Fin.sum_univ_three, Complex.mul_re]
  dsimp only [c] at hprod
  nlinarith only [neg_abs_le ((mFourier e₂ x).re * v 0 * v 1), hprod, hcross, sq_nonneg (v 2)]

theorem noFlatOn_univ : NoFlatOn tensor.field Set.univ := by
  have he : e₁ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [e₁] at h0
  apply tensor.noFlatOn_univ_of_directionSupport e₁ he _ (7/4) (by norm_num) elliptic
  apply tensor.directionSupport_of_frequencies e₁
  intro g hg
  obtain rfl : g = e₂ := Finset.mem_singleton.mp hg
  norm_num [modeMark, e₁, e₂, Fin.sum_univ_three]

end PeriodicAcoustic.MixedDirectionExample
