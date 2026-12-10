import PeriodicAcoustic.Class71OpticalSliceRowsOperator

/-! A second axial harmonic gives a positive commutator norm. The same
slice norm vanishes wherever both transformed coefficients are stationary. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class60

attribute [local instance] circleHaarMeasureSpace

theorem opticalAxialSliceCommOperator_single
    (a q : C(Cell,ℝ)) (y : TransverseCell) (hS : Summable (opticalAxialSliceCommEnvelope a q))
    (n m : ℤ) :
    opticalAxialSliceCommOperator a q y hS (lp.single 2 m (1 : ℂ)) n =
      opticalAxialSliceCommMatrix a q y n m := by
  rw [opticalAxialSliceCommOperator_apply,tsum_eq_single m]
  · simp [lp.single_apply]
  · intro r hr
    simp [lp.single_apply,hr]

theorem opticalAxialSliceCommMatrix_norm_le_rowNorm
    (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (y : TransverseCell) (j : Fin 2) (n m : ℤ)
    (hH : ∀ k, H y j k = if j = k then 1 else 0) :
    ‖opticalAxialSliceCommMatrix (a j) (q j) y n m‖ ≤ opticalPointwiseSliceNorm a q H hS y := by
  let f : OpticalAxialCoefficients := lp.single 2 m (1 : ℂ)
  let T := opticalSliceRowsOperator a q H hS y
  have hf : ‖f‖ = 1 := by
    simpa only [f,norm_one] using lp.norm_single (E := fun _ : ℤ => ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) m (1 : ℂ)
  have hRow : T f j = opticalAxialSliceCommOperator (a j) (q j) y (hS j) f := by
    rw [show T f j = opticalSliceRowsOperator a q H hS y f j from rfl,
      opticalSliceRowsOperator_apply]
    rw [Finset.sum_eq_single j]
    · simp [hH]
    · intro k _ hk
      simp [hH,Ne.symm hk]
    · simp
  change _ ≤ ‖T‖
  calc
    _ = ‖(T f j) n‖ := by
      rw [hRow,opticalAxialSliceCommOperator_single]
    _ ≤ ‖T f j‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (T f j) n
    _ ≤ ‖T f‖ := PiLp.norm_apply_le (T f) j
    _ ≤ _ := by simpa only [hf,mul_one] using T.le_opNorm f

theorem opticalPointwiseSliceNorm_pos_of_second_harmonic
    (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (y : TransverseCell) (j : Fin 2)
    (hH : ∀ k, H y j k = if j = k then 1 else 0)
    (hA : axialSliceFourierCoeff (a j) y 2 ≠ 0) :
    0 < opticalPointwiseSliceNorm a q H hS y := by
  by_contra! h
  have he (n m : ℤ) : opticalAxialSliceCommMatrix (a j) (q j) y n m = 0 :=
    norm_le_zero_iff.mp ((opticalAxialSliceCommMatrix_norm_le_rowNorm a q H hS y j n m hH).trans h)
  let A := axialSliceFourierCoeff (a j) y 2
  let Q := axialSliceFourierCoeff (q j) y 2
  have h₀ : (-2 : ℂ)*(-3*(Real.pi : ℂ)*A-Complex.I*Q) = 0 := by
    have hEq : opticalAxialSliceCommMatrix (a j) (q j) y 0 (-2) =
        (-2 : ℂ)*(-3*(Real.pi : ℂ)*A-Complex.I*Q) := by
      norm_num [opticalAxialSliceCommMatrix,axialMomentumSign,Class60.axialMomentum,A,Q]
      ring_nf
      simp
    rw [← hEq]
    exact he 0 (-2)
  have h₁ : (-2 : ℂ)*(-(Real.pi : ℂ)*A-Complex.I*Q) = 0 := by
    have hEq : opticalAxialSliceCommMatrix (a j) (q j) y 1 (-1) =
        (-2 : ℂ)*(-(Real.pi : ℂ)*A-Complex.I*Q) := by
      norm_num [opticalAxialSliceCommMatrix,axialMomentumSign,Class60.axialMomentum,A,Q]
      ring_nf
      simp
    rw [← hEq]
    exact he 1 (-1)
  have hp : (4 : ℂ)*(Real.pi : ℂ)*A = 0 := by linear_combination h₀-h₁
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hA) hp

private theorem optical_axialSliceFourierCoeff_eq_zero_of_constant
    (a : C(Cell,ℝ)) (y : TransverseCell) (k : ℤ) (hk : k ≠ 0)
    (c : ℝ) (h : ∀ t, a (axialCirclePoint t y) = c) :
    axialSliceFourierCoeff a y k = 0 := by
  have hf := congrFun (fourierCoeff_fourier (T := 1) (0 : ℤ)) k
  have hi : (∫ t : UnitAddCircle, fourier (-k) t ∂AddCircle.haarAddCircle) = 0 := by
    simpa only [fourierCoeff,smul_eq_mul,Pi.single_apply,ite_eq_right (fun h => (hk h).elim),
      fourier_zero,ContinuousMap.one_apply,mul_one] using hf
  simp only [axialSliceFourierCoeff,fourierCoeff,h,smul_eq_mul,integral_mul_const,hi,zero_mul]

theorem opticalPointwiseSliceNorm_eq_zero_of_constant
    (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (y : TransverseCell) (A Q : Fin 2 → ℝ)
    (ha : ∀ j t, a j (axialCirclePoint t y) = A j)
    (hq : ∀ j t, q j (axialCirclePoint t y) = Q j) :
    opticalPointwiseSliceNorm a q H hS y = 0 := by
  have hM (j : Fin 2) (n m : ℤ) : opticalAxialSliceCommMatrix (a j) (q j) y n m = 0 := by
    by_cases h : n = m
    · subst m
      simp [opticalAxialSliceCommMatrix]
    · simp [opticalAxialSliceCommMatrix,
        optical_axialSliceFourierCoeff_eq_zero_of_constant (a j) y (n-m) (sub_ne_zero.mpr h) _ (ha j),
        optical_axialSliceFourierCoeff_eq_zero_of_constant (q j) y (n-m) (sub_ne_zero.mpr h) _ (hq j)]
  have hO (j : Fin 2) : opticalAxialSliceCommOperator (a j) (q j) y (hS j) = 0 := by
    ext f n
    simp [opticalAxialSliceCommOperator_apply,hM]
  have hT : opticalSliceRowsOperator a q H hS y = 0 := by
    apply ContinuousLinearMap.ext
    intro f
    apply PiLp.ext
    intro j
    simp [opticalSliceRowsOperator_apply,hO]
  simp [opticalPointwiseSliceNorm,hT]

end PeriodicAcoustic.Class71
