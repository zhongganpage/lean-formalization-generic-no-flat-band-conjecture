import PeriodicAcoustic.Class65PhysicalTraceLower
import PeriodicAcoustic.Class59MaterialPhysicalPair

/-! The exact two removed Class 65 center links form a vertical Fourier
shift and its adjoint on the physical retained block. -/

noncomputable section

open Matrix UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class37 Class59

def oppositeShiftCoefficient (p : DetuningRegime) (n : ℤ) : ℂ :=
  if n = 0 ∨ n = 1 then Complex.I*((p.removedCrossing : ℝ) : ℂ) else 0

theorem signedAxialEntry_opposite_upward (p : DetuningRegime) (y : Class43.TransverseCell)
    (n : ℤ) (hn : n = 0 ∨ n = 1) :
    p.signedAxialEntry y n (n-2) = p.oppositeShiftCoefficient n*fourier 1 (y 1) := by
  have hf : p.signedMomentumFactor n (n-2) =
      ((((p.theta : ℝ)^2+3/4)/(p.theta : ℝ) : ℝ) : ℂ)*Complex.I := by
    rcases hn with rfl | rfl
    · rw [p.signedMomentumFactor_opposite_sign 0 (0-2) (by norm_num [axialSign])]
      norm_num [axialSign, axialMomentumReal]
    · rw [p.signedMomentumFactor_opposite_sign 1 (1-2) (by norm_num [axialSign])]
      norm_num [axialSign, axialMomentumReal]
  rw [signedAxialEntry, show n-(n-2) = 2 by omega, hf]
  simp only [Class56.axialSliceFourierCoeff_alpha_explicit, Class56.secondAxialHarmonic,
    oppositeShiftCoefficient, hn, ite_true, removedCrossing]
  push_cast
  ring

def oppositeForward (p : DetuningRegime) : RetainedMatrix := fun i j =>
  if retainedLabel i-retainedLabel j = 2 then p.oppositeShiftCoefficient (retainedLabel i) else 0

def oppositeDirections (p : DetuningRegime) (k : Fin 5) : RetainedMatrix :=
  if k = 4 then p.oppositeForward else 0

def oppositeFourierOperator (p : DetuningRegime) : ReflectedBlocks (Fin 4) →L[ℂ] ReflectedBlocks (Fin 4) :=
  transverseMaterialOperator (blockCLM 0) (fun k => blockCLM (p.oppositeDirections k))

private theorem verticalCharacter (y : Class43.TransverseCell) :
    mFourier (resonantShift 4) y = fourier 1 (y 1) := by
  change mFourier (![0,1] : TransverseMode) y = _
  simp [mFourier, Fin.prod_univ_two, fourier_apply]

def oppositeEntry (p : DetuningRegime) (y : Class43.TransverseCell) (n m : ℤ) : ℂ :=
  (fourier 1 (y 1) : ℂ)*(if n-m = 2 then p.oppositeShiftCoefficient n else 0)+
    conj (fourier 1 (y 1) : ℂ)*conj (if m-n = 2 then p.oppositeShiftCoefficient m else 0)

theorem oppositeMaterialSymbol (p : DetuningRegime) (y : Class43.TransverseCell) (i j : RetainedRow) :
    transverseMaterialSymbol 0 p.oppositeDirections y i j =
      p.oppositeEntry y (retainedLabel i) (retainedLabel j) := by
  have hSum :
      (∑ k : Fin 5, (mFourier (resonantShift k) y • p.oppositeDirections k+
        mFourier (-resonantShift k) y • (p.oppositeDirections k)ᴴ)) =
      mFourier (resonantShift 4) y • p.oppositeForward+
        mFourier (-resonantShift 4) y • p.oppositeForwardᴴ := by
    rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_univ _)]
    · simp [oppositeDirections]
    · intro k _ hk
      simp [oppositeDirections, hk]
  rw [transverseMaterialSymbol, hSum, zero_add, mFourier_neg, verticalCharacter]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    Complex.star_def, oppositeForward, oppositeEntry]

set_option maxHeartbeats 800000 in
private theorem oppositeEntry_quadratic_re (p : DetuningRegime) (y : Class43.TransverseCell)
    (v : ℤ → ℂ) :
    (∑ i : RetainedRow, ∑ j : RetainedRow, conj (v (retainedLabel i))*
      p.oppositeEntry y (retainedLabel i) (retainedLabel j)*v (retainedLabel j)).re =
      p.removedCenterForm y v := by
  let A (n : ℤ) := conj (v n)*p.oppositeShiftCoefficient n*fourier 1 (y 1)*v (n-2)
  have hsum : (∑ i : RetainedRow, ∑ j : RetainedRow, conj (v (retainedLabel i))*
        p.oppositeEntry y (retainedLabel i) (retainedLabel j)*v (retainedLabel j)) =
        A 0+conj (A 0)+A 1+conj (A 1) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      retainedLabel, reflectedRow, oppositeEntry, oppositeShiftCoefficient, A]
    norm_num [map_mul]
    ring
  have h0 : (A 0).re = p.centerPair y v 0 (-2) := by
    unfold centerPair A
    rw [show (-2 : ℤ) = 0-2 by decide, p.signedAxialEntry_opposite_upward y 0 (Or.inl rfl)]
    congr 1
    ring
  have h1 : (A 1).re = p.centerPair y v 1 (-1) := by
    unfold centerPair A
    rw [show (-1 : ℤ) = 1-2 by decide, p.signedAxialEntry_opposite_upward y 1 (Or.inr rfl)]
    congr 1
    ring
  rw [hsum]
  simp only [Complex.add_re, Complex.conj_re, h0,h1, removedCenterForm]
  ring

theorem physicalRemovedCenter_eq_fourier (p : DetuningRegime) (u : formGraph 0) :
    p.physicalRemovedCenter u =
      (inner ℂ (retainedPhysicalFourier (formGraphValue 0 u))
        (p.oppositeFourierOperator (retainedPhysicalFourier (formGraphValue 0 u)))).re := by
  let v := retainedPhysicalFourier (formGraphValue 0 u)
  have hInt := transverseMaterialSymbol_pairing_integrable 0 p.oppositeDirections v v
  unfold oppositeFourierOperator
  rw [← p.integral_removedCenterForm u, transverseMaterialOperator_pairing_eq_integral]
  rw [← RCLike.re_eq_complex_re, ← integral_re hInt]
  apply integral_congr_ae
  filter_upwards with y
  rw [← p.oppositeEntry_quadratic_re y (rowAmplitude (formGraphValue 0 u) y)]
  simp only [v, transversePhysicalRow_retainedPhysicalFourier, retainedLabel, rowAmplitude,
    dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
    p.oppositeMaterialSymbol, RCLike.re_eq_complex_re]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _))

private theorem blockCLM_adjoint (A : RetainedMatrix) : (blockCLM A).adjoint = blockCLM Aᴴ := by
  change star (blockCLM A) = _
  rw [← map_star]
  rfl

theorem oppositeFourierOperator_apply (p : DetuningRegime) (u : ReflectedBlocks (Fin 4))
    (m : TransverseMode) :
    p.oppositeFourierOperator u m =
      blockCLM p.oppositeForward (u (m-resonantShift 4))+
        blockCLM p.oppositeForwardᴴ (u (m+resonantShift 4)) := by
  unfold oppositeFourierOperator
  rw [transverseMaterialOperator_apply]
  simp only [blockCLM_adjoint, map_zero, _root_.zero_apply, zero_add]
  rw [Finset.sum_eq_single_of_mem 4 (Finset.mem_univ _)]
  · simp [oppositeDirections]
  · intro k _ hk
    simp [oppositeDirections, hk]

end PeriodicAcoustic.Class65.DetuningRegime
