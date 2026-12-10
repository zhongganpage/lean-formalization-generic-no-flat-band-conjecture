import PeriodicAcoustic.Class37FullTransversePotential
import PeriodicAcoustic.CoordinateScalarConductivity

/-! Physical weak transport by a product chart that keeps the axial
coordinate fixed and changes only the two transverse coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The quotient map in the two transverse coordinates. -/
def transverseTorusProjection (y : TransversePhase) : TransverseCell := fun j => (y j : UnitAddCircle)

/-- The lift of a periodic transverse displacement to the covering plane. -/
def transverseDisplacementLift (η : Fin 2 → TransverseCell → ℝ) (y : TransversePhase) : TransversePhase :=
  fun j => y j+η j (transverseTorusProjection y)

/-- The same displacement in physical dimension three, fixing the axial coordinate. -/
def transverseProductDisplacement (η : Fin 2 → TransverseCell → ℝ) : Fin 3 → Cell → ℝ :=
  Fin.cases (fun _ => 0) (fun j x => η j (transversePoint x))

theorem transverseProductDisplacement_smooth (η : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection)) :
    SmoothDisplacement (transverseProductDisplacement η) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact (hη j).comp (contDiff_pi.mpr fun l => contDiff_apply ℝ ℝ l.succ)

theorem transverseProductDisplacement_leftInverse (η ζ : Fin 2 → TransverseCell → ℝ)
    (h : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η)) :
    Function.LeftInverse (displacementLift (transverseProductDisplacement ζ))
      (displacementLift (transverseProductDisplacement η)) := by
  intro x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [displacementLift,transverseProductDisplacement]
  · exact congrFun (h (fun j => x j.succ)) j

/-- The Jacobian matrix of the transverse chart, evaluated on the torus. -/
def transverseDisplacementMatrix (η : Fin 2 → TransverseCell → ℝ) (y : TransverseCell) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (if i = j then 1 else 0)+deriv (fun t : ℝ => η i (y+Pi.single j (t : UnitAddCircle))) 0

private theorem transversePoint_add_axialShift (x : Cell) (t : ℝ) :
    transversePoint (x+coordinateShift 0 t) = transversePoint x := by
  funext j
  simp [transversePoint,coordinateShift]

private theorem transversePoint_add_transverseShift (x : Cell) (j : Fin 2) (t : ℝ) :
    transversePoint (x+coordinateShift j.succ t) = transversePoint x+Pi.single j (t : UnitAddCircle) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [transversePoint,coordinateShift]
  · have hs : i.succ ≠ j.succ := fun e => h (Fin.succ_injective _ e)
    simp [transversePoint,coordinateShift,Pi.single_eq_of_ne h,Pi.single_eq_of_ne hs]

theorem transverseProductDisplacement_matrix (η : Fin 2 → TransverseCell → ℝ) (x : Cell) :
    displacementMatrix (transverseProductDisplacement η) x =
      paddedTransverseMatrix 1 (transverseDisplacementMatrix η (transversePoint x)) := by
  funext i j
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [displacementMatrix,transverseProductDisplacement,realCoordinateDeriv]
    · simp [displacementMatrix,transverseProductDisplacement,realCoordinateDeriv,Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [displacementMatrix,transverseProductDisplacement,realCoordinateDeriv,Fin.succ_ne_zero,
        transversePoint_add_axialShift]
    · simp [displacementMatrix,transverseProductDisplacement,realCoordinateDeriv,transverseDisplacementMatrix,
        transversePoint_add_transverseShift]

/-- The determinant and inverse-Jacobian density are independent of the
axial coordinate, as required by the transverse reduction. -/
theorem transverseProductDisplacement_jacobian (η : Fin 2 → TransverseCell → ℝ) (x : Cell) :
    displacementJacobian (transverseProductDisplacement η) x =
      |Matrix.det (transverseDisplacementMatrix η (transversePoint x))| := by
  let D := transverseDisplacementMatrix η (transversePoint x)
  unfold displacementJacobian
  rw [transverseProductDisplacement_matrix]
  change |Matrix.det (paddedTransverseMatrix 1 D)| = |Matrix.det D|
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  rw [Matrix.det_fin_three (paddedTransverseMatrix 1 D),Matrix.det_fin_two D]
  simp only [h1,h2,paddedTransverseMatrix_zero_zero,paddedTransverseMatrix_zero_succ,
    paddedTransverseMatrix_succ_zero,paddedTransverseMatrix_succ_succ]
  ring_nf

private theorem paddedTransverse_congruence (a : ℝ) (D G M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, (∑ p, ∑ r, D i p * G p r * D j r) = M i j) (i j : Fin 3) :
    (∑ p, ∑ r, paddedTransverseMatrix 1 D i p * paddedTransverseMatrix a G p r *
      paddedTransverseMatrix 1 D j r) = paddedTransverseMatrix a M i j := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      simp only [h1,h2,paddedTransverseMatrix_zero_succ,zero_mul,add_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      rw [h1,h2]
      simpa only [paddedTransverseMatrix_succ_succ,Fin.sum_univ_two] using h i j

/-- The physical padded tensor in an arbitrary smooth transverse chart
transports to the prescribed constant principal matrix times the inverse
Jacobian density. The identity marking preserves each phase. -/
theorem transverseProductDisplacement_present_iff_weighted
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (a : ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = M i j) :
    let ρ := displacementJacobian (transverseProductDisplacement ζ)
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      Present (stationaryField (fun _ => a) G 0) k E ↔
        PresentWithPotential (fun x i j => ρ x * paddedTransverseMatrix a M i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η hη
  have hψ := transverseProductDisplacement_smooth ζ hζ
  have hleft := transverseProductDisplacement_leftInverse η ζ hl
  have hright := transverseProductDisplacement_leftInverse ζ η hr
  let ρ := displacementJacobian ψ
  let A := stationaryField (fun _ => a) G 0
  let C : Field := fun x i j => ρ x*paddedTransverseMatrix a M i j
  apply smooth_displacement_present_iff_weighted χ ψ hχ hψ hleft hright A C
  intro x i j
  change displacementJacobian χ x * (ρ (displacementMap χ x)*paddedTransverseMatrix a M i j) = _
  rw [← mul_assoc,inverse_displacement_jacobian hχ hψ hleft,one_mul,transverseProductDisplacement_matrix]
  exact (paddedTransverse_congruence a (transverseDisplacementMatrix η (transversePoint x))
    (G (transversePoint x)) M (hG (transversePoint x)) i j).symm

end PeriodicAcoustic.Class37
