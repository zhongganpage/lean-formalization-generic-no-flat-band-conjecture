import PeriodicAcoustic.Class63FiniteLiteralLift

/-! On any finite lifted Fourier section the dependence on the
normalized energy is exactly a scalar times the copy exchange. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

def finiteLiftCopyExchange (S : Finset TransverseIndex) :
    (LiftRow × {m // m ∈ S}) ≃ (LiftRow × {m // m ∈ S}) where
  toFun j := (exchangeLiftCopies j.1,j.2)
  invFun j := (exchangeLiftCopies j.1,j.2)
  left_inv j := Prod.ext (exchangeLiftCopies_twice j.1) rfl
  right_inv j := Prod.ext (exchangeLiftCopies_twice j.1) rfl

def finiteLiftCopyIsometry (S : Finset TransverseIndex) :
    FiniteLiftRows S ≃ₗᵢ[ℂ] FiniteLiftRows S :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finiteLiftCopyExchange S)

theorem finiteLiftCopyIsometry_apply (S : Finset TransverseIndex)
    (x : FiniteLiftRows S) (j : LiftRow × {m // m ∈ S}) :
    finiteLiftCopyIsometry S x j = x (exchangeLiftCopies j.1,j.2) := rfl

theorem finiteLiftOperator_energy_sub (S : Finset TransverseIndex) (r : WindowRow) (e e₀ : ℝ) :
    finiteLiftOperator S r e-finiteLiftOperator S r e₀ =
      ((e-e₀ : ℝ) : ℂ) • (finiteLiftCopyIsometry S).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro j
  rw [sub_apply,PiLp.sub_apply,finiteLiftOperator_apply,finiteLiftOperator_apply,smul_apply,PiLp.smul_apply]
  change _ = ((e-e₀ : ℝ) : ℂ)*finiteLiftCopyIsometry S x j
  rw [finiteLiftCopyIsometry_apply]
  push_cast
  ring

theorem norm_finiteLiftOperator_energy_sub_le (S : Finset TransverseIndex) (r : WindowRow) (e e₀ : ℝ) :
    ‖finiteLiftOperator S r e-finiteLiftOperator S r e₀‖ ≤ |e-e₀| := by
  rw [finiteLiftOperator_energy_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  change ‖((e-e₀ : ℝ) : ℂ) • finiteLiftCopyIsometry S x‖ ≤ |e-e₀| * ‖x‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]

end PeriodicAcoustic.Class63
