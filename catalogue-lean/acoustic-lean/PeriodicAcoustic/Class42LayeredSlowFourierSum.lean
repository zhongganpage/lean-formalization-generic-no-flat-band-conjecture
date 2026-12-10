import PeriodicAcoustic.Class42LayeredSlowHighEnergy
import PeriodicAcoustic.Class38LayeredPhysicalBridgeSum

/-! A finite slow Fourier row keeps its literal physical multiplier
and obeys the sum of the retained hop bounds. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class42

open Class38

private theorem firstChannelMultiplier_fourier (n : ℤ) :
    firstChannelMultiplier (fourier n) = characterL2Mul (firstChannelCharacter n) := by
  rw [firstChannelMultiplier, ← continuousScalarL2Mul_character]
  apply congrArg continuousScalarL2Mul
  ext x
  change fourier n (x 1) = mFourier (firstChannelCharacter n) x
  simp [firstChannelCharacter,mFourier,Fin.prod_univ_succ]

/-- The finite sum of conductivity-weighted physical hops is exactly
the compression of the finite first-coordinate Fourier polynomial. -/
theorem layeredShellBridge_finset_fourier_eq
    (P Q M : CellL2 →L[ℂ] CellL2) (S : Finset ℤ) (c : ℤ → ℂ) :
    layeredShellBridge P Q M (∑ n ∈ S, c n • fourier n) =
      ∑ n ∈ S, c n • P.comp (M.comp ((characterL2Mul (firstChannelCharacter n)).comp Q)) := by
  let coord : C(Cell, UnitAddCircle) := ⟨fun x => x 1,continuous_apply 1⟩
  let T := continuousScalarL2Mul.comp (ContinuousMap.compCLM ℂ ℂ coord)
  let C := ContinuousLinearMap.compL ℂ CellL2 CellL2 CellL2
  let R := ((C (P.comp M)).comp (C.flip Q)).comp T
  have hR (g : C(UnitAddCircle,ℂ)) : R g = layeredShellBridge P Q M g := rfl
  rw [← hR, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul,hR,layeredShellBridge,firstChannelMultiplier_fourier]

/-- A common physical hop tolerance bounds the actual finite Fourier
row by that tolerance times the retained absolute coefficient sum. -/
theorem layeredShellBridge_finset_fourier_opNorm_le
    (P Q M : CellL2 →L[ℂ] CellL2) (S : Finset ℤ) (c : ℤ → ℂ) {δ : ℝ}
    (hcap : ∀ n ∈ S,
      ‖P.comp (M.comp ((characterL2Mul (firstChannelCharacter n)).comp Q))‖ ≤ δ) :
    ‖layeredShellBridge P Q M (∑ n ∈ S, c n • fourier n)‖ ≤ δ * ∑ n ∈ S, ‖c n‖ := by
  rw [layeredShellBridge_finset_fourier_eq,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_smul,mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hcap n hn) (norm_nonneg _)

end PeriodicAcoustic.Class42
