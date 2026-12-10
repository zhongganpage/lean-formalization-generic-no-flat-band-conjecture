import PeriodicAcoustic.Class62SecondCenterPhysical
import PeriodicAcoustic.Class62SecondCenterVertical

/-! The removed physical term is precisely a constant-matrix vertical
Fourier shift plus its adjoint on the actual retained coefficient vector. -/

noncomputable section

open Matrix UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class62

open Class37 Class59

def secondCenterForward : RetainedMatrix := fun i j =>
  if retainedLabel i - retainedLabel j = 2 then
    secondCenterShiftCoefficient (retainedLabel i)
  else 0

def secondCenterDirections (k : Fin 5) : RetainedMatrix :=
  if k = 4 then secondCenterForward else 0

def secondCenterFourierOperator : ReflectedBlocks (Fin 4) →L[ℂ] ReflectedBlocks (Fin 4) :=
  transverseMaterialOperator (blockCLM 0) (fun k => blockCLM (secondCenterDirections k))

private theorem verticalCharacter (y : Class43.TransverseCell) :
    mFourier (resonantShift 4) y = fourier 1 (y 1) := by
  change mFourier (![0,1] : TransverseMode) y = _
  simp [mFourier, Fin.prod_univ_two, fourier_apply]

private theorem secondCenterEntry_eq_shift_terms (y : Class43.TransverseCell) (r m : ℤ) :
    secondCenterEntry y r m =
      (fourier 1 (y 1) : ℂ) * (if r-m = 2 then secondCenterShiftCoefficient r else 0) +
      conj (fourier 1 (y 1) : ℂ) * conj (if m-r = 2 then secondCenterShiftCoefficient m else 0) := by
  by_cases hp : r-m = 2
  · have hrev : m-r ≠ 2 := by omega
    rw [ite_eq_left hp, ite_eq_right hrev, show m = r-2 by omega, secondCenterEntry_upward]
    simp only [map_zero]
    ring
  · by_cases hm : m-r = 2
    · rw [ite_eq_right hp, ite_eq_left hm, ← secondCenterEntry_conj y r m,
        show r = m-2 by omega, secondCenterEntry_upward]
      simp only [map_mul]
      ring
    · have hneg : r-m ≠ -2 := by omega
      simp [secondCenterEntry, hp, hm, hneg]

theorem secondCenterMaterialSymbol (y : Class43.TransverseCell) (i j : RetainedRow) :
    transverseMaterialSymbol 0 secondCenterDirections y i j =
      secondCenterEntry y (retainedLabel i) (retainedLabel j) := by
  have hSum :
      (∑ k : Fin 5, (mFourier (resonantShift k) y • secondCenterDirections k +
        mFourier (-resonantShift k) y • (secondCenterDirections k)ᴴ)) =
      mFourier (resonantShift 4) y • secondCenterForward +
        mFourier (-resonantShift 4) y • secondCenterForwardᴴ := by
    rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_univ _)]
    · simp [secondCenterDirections]
    · intro k _ hk
      simp [secondCenterDirections, hk]
  rw [transverseMaterialSymbol, hSum, zero_add, mFourier_neg, verticalCharacter,
    secondCenterEntry_eq_shift_terms]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    Complex.star_def, secondCenterForward]

theorem secondCenterPairing_eq_fourier (u : formGraph 0) :
    secondCenterPairing u =
      (inner ℂ (retainedPhysicalFourier (formGraphValue 0 u))
        (secondCenterFourierOperator (retainedPhysicalFourier (formGraphValue 0 u)))).re := by
  unfold secondCenterFourierOperator
  rw [secondCenterPairing_eq_integral, transverseMaterialOperator_pairing_eq_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [transversePhysicalRow_retainedPhysicalFourier, retainedLabel, rowAmplitude,
    secondCenterQuadratic, dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def,
    Finset.mul_sum, secondCenterMaterialSymbol]
  exact Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _))

private theorem blockCLM_adjoint (A : RetainedMatrix) : (blockCLM A).adjoint = blockCLM Aᴴ := by
  change star (blockCLM A) = _
  rw [← map_star]
  rfl

theorem secondCenterFourierOperator_apply (u : ReflectedBlocks (Fin 4)) (m : TransverseMode) :
    secondCenterFourierOperator u m =
      blockCLM secondCenterForward (u (m-resonantShift 4)) +
        blockCLM secondCenterForwardᴴ (u (m+resonantShift 4)) := by
  unfold secondCenterFourierOperator
  rw [transverseMaterialOperator_apply]
  simp only [blockCLM_adjoint, map_zero, _root_.zero_apply, zero_add]
  rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_univ _)]
  · simp [secondCenterDirections]
  · intro k _ hk
    simp [secondCenterDirections, hk]

end PeriodicAcoustic.Class62

