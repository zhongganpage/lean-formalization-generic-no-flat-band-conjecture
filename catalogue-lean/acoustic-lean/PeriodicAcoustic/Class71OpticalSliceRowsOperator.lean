import PeriodicAcoustic.Class71OpticalAxialSliceMatrix

/-! The two optical rows form a single bounded slice operator. Its norm
is the coefficient entering the pointwise weighted criterion. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class43

attribute [local instance] circleHaarMeasureSpace

def opticalAxialSliceCommOperator (a q : C(Cell,ℝ)) (y : TransverseCell)
    (hS : Summable (opticalAxialSliceCommEnvelope a q)) :
    OpticalAxialCoefficients →L[ℂ] OpticalAxialCoefficients :=
  (exists_opticalAxialSliceCommOperator a q y hS).choose

theorem opticalAxialSliceCommOperator_norm_le (a q : C(Cell,ℝ)) (y : TransverseCell)
    (hS : Summable (opticalAxialSliceCommEnvelope a q)) :
    ‖opticalAxialSliceCommOperator a q y hS‖ ≤ ∑' j, opticalAxialSliceCommEnvelope a q j :=
  (exists_opticalAxialSliceCommOperator a q y hS).choose_spec.1

theorem opticalAxialSliceCommOperator_apply (a q : C(Cell,ℝ)) (y : TransverseCell)
    (hS : Summable (opticalAxialSliceCommEnvelope a q)) (f : OpticalAxialCoefficients) (n : ℤ) :
    opticalAxialSliceCommOperator a q y hS f n = ∑' m, opticalAxialSliceCommMatrix a q y n m*f m :=
  (exists_opticalAxialSliceCommOperator a q y hS).choose_spec.2 f n

abbrev OpticalSliceRows := PiLp 2 (fun _ : Fin 2 => OpticalAxialCoefficients)

def opticalSliceRowsOperator (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j))) (y : TransverseCell) :
    OpticalAxialCoefficients →L[ℂ] OpticalSliceRows :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => OpticalAxialCoefficients)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, (H y i j : ℂ) • opticalAxialSliceCommOperator (a j) (q j) y (hS j))

def opticalPointwiseSliceNorm (a q : Fin 2 → C(Cell,ℝ)) (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j))) (y : TransverseCell) : ℝ :=
  ‖opticalSliceRowsOperator a q H hS y‖

theorem opticalSliceRowsOperator_apply (a q : Fin 2 → C(Cell,ℝ))
    (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (y : TransverseCell) (f : OpticalAxialCoefficients) (i : Fin 2) :
    opticalSliceRowsOperator a q H hS y f i =
      ∑ j, (H y i j : ℂ) • opticalAxialSliceCommOperator (a j) (q j) y (hS j) f := by
  change (∑ j, (H y i j : ℂ) • opticalAxialSliceCommOperator (a j) (q j) y (hS j)) f = _
  simp only [sum_apply,smul_apply]

theorem opticalSliceRowsOperator_sq_le (a q : Fin 2 → C(Cell,ℝ))
    (H : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hS : ∀ j, Summable (opticalAxialSliceCommEnvelope (a j) (q j)))
    (y : TransverseCell) (f : OpticalAxialCoefficients) :
    (∑ i, ‖opticalSliceRowsOperator a q H hS y f i‖^2) ≤
      (opticalPointwiseSliceNorm a q H hS y)^2*‖f‖^2 := by
  let T := opticalSliceRowsOperator a q H hS y
  have h := T.le_opNorm f
  rw [← PiLp.norm_sq_eq_of_L2]
  change ‖T f‖^2 ≤ ‖T‖^2*‖f‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end PeriodicAcoustic.Class71

