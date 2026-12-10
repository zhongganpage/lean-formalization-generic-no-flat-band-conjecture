import PeriodicAcoustic.Class70StretchedPrincipal
import PeriodicAcoustic.CoordinateScalarConductivity

/-! The two-component physical shear is an exact periodic change of
coordinates in the real weak fibre. -/

noncomputable section

open UnitAddTorus Matrix
open scoped ContDiff BigOperators Matrix

namespace PeriodicAcoustic.Class70

def stretchedLayeredDisplacement (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ)
    (i : Fin 3) (x : Cell) : ℝ :=
  Fin.cases 0 (fun j => d*ψ j (x 0)) i

theorem smooth_stretchedLayeredDisplacement
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle))) :
    SmoothDisplacement (stretchedLayeredDisplacement ψ d) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact contDiff_const.mul ((hψ j).comp (contDiff_apply ℝ ℝ (0 : Fin 3)))

theorem stretchedLayeredDisplacement_leftInverse
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) :
    Function.LeftInverse (displacementLift (stretchedLayeredDisplacement ψ (-d)))
      (displacementLift (stretchedLayeredDisplacement ψ d)) := by
  intro z
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [displacementLift,stretchedLayeredDisplacement,Fin.cases_zero,add_zero]
  · simp only [displacementLift,stretchedLayeredDisplacement,Fin.cases_succ,torusProjection,
      Fin.cases_zero,add_zero,neg_mul,add_neg_cancel_right]

theorem stretchedLayeredDisplacement_rightInverse
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) :
    Function.RightInverse (displacementLift (stretchedLayeredDisplacement ψ (-d)))
      (displacementLift (stretchedLayeredDisplacement ψ d)) := by
  intro z
  simpa only [neg_neg] using stretchedLayeredDisplacement_leftInverse ψ (-d) z

theorem stretchedLayeredDisplacement_map_leftInverse
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) :
    Function.LeftInverse (displacementMap (stretchedLayeredDisplacement ψ (-d)))
      (displacementMap (stretchedLayeredDisplacement ψ d)) := by
  intro x
  obtain ⟨z,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,stretchedLayeredDisplacement_leftInverse]

theorem stretchedLayeredDisplacement_map_axial
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) (x : Cell) :
    displacementMap (stretchedLayeredDisplacement ψ d) x 0 = x 0 := by
  simp [displacementMap,stretchedLayeredDisplacement,torusProjection,Pi.add_apply]

theorem displacementMatrix_stretchedLayeredDisplacement
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) (x : Cell) :
    Matrix.of (displacementMatrix (stretchedLayeredDisplacement ψ d) x) =
      layeredShearMatrix (fun j => d*realCoordinateDeriv 0 (fun y : Cell => ψ j (y 0)) x) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.of_apply,displacementMatrix,stretchedLayeredDisplacement,layeredShearMatrix,
      realCoordinateDeriv]
  · simp [Matrix.of_apply,displacementMatrix,stretchedLayeredDisplacement,layeredShearMatrix,
      realCoordinateDeriv,Ne.symm (Fin.succ_ne_zero j)]
  · simp [Matrix.of_apply,displacementMatrix,stretchedLayeredDisplacement,layeredShearMatrix,
      realCoordinateDeriv]
  · simp [Matrix.of_apply,displacementMatrix,stretchedLayeredDisplacement,layeredShearMatrix,
      realCoordinateDeriv,coordinateShift,Fin.succ_ne_zero]

theorem jacobian_stretchedLayeredDisplacement
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) (x : Cell) :
    displacementJacobian (stretchedLayeredDisplacement ψ d) x = 1 := by
  unfold displacementJacobian
  change |Matrix.det (Matrix.of (displacementMatrix (stretchedLayeredDisplacement ψ d) x))| = 1
  rw [displacementMatrix_stretchedLayeredDisplacement]
  let s := fun j : Fin 2 => d*realCoordinateDeriv 0 (fun y : Cell => ψ j (y 0)) x
  have he : layeredShearMatrix s = !![1,0,0; s 0,1,0; s 1,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change |(layeredShearMatrix s).det| = 1
  rw [he]
  simp [Matrix.det_fin_three]

def stretchedLayeredPushedField (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ) (A : Field) : Field :=
  fun x i j =>
    let y := displacementMap (stretchedLayeredDisplacement ψ (-d)) x
    let J := Matrix.of (displacementMatrix (stretchedLayeredDisplacement ψ d) y)
    (J*Matrix.of (A y)*J.transpose) i j

/-- The physical shear has unit Jacobian and preserves the real phase
and the physical spectral parameter. -/
theorem stretchedLayeredPushedField_present_iff
    (ψ : Fin 2 → UnitAddCircle → ℝ) (d : ℝ)
    (hψ : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle)))
    (A : Field) (k : Phase) (E : ℝ) :
    Present (stretchedLayeredPushedField ψ d A) k E ↔ Present A k E := by
  let χ := stretchedLayeredDisplacement ψ d
  let ξ := stretchedLayeredDisplacement ψ (-d)
  have hTransform (x : Cell) (i j : Fin 3) :
      displacementJacobian χ x *
          stretchedLayeredPushedField ψ d A (displacementMap χ x) i j =
        ∑ p, ∑ r, displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r := by
    simp only [χ,jacobian_stretchedLayeredDisplacement,one_mul,stretchedLayeredPushedField,
      stretchedLayeredDisplacement_map_leftInverse ψ d x,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  obtain ⟨hρ,h⟩ := smooth_displacement_present_iff_weighted χ ξ
    (smooth_stretchedLayeredDisplacement ψ d hψ) (smooth_stretchedLayeredDisplacement ψ (-d) hψ)
    (stretchedLayeredDisplacement_leftInverse ψ d) (stretchedLayeredDisplacement_rightInverse ψ d)
    A (stretchedLayeredPushedField ψ d A) hTransform
  have hI (u : CellL2) : potentialOperator (displacementJacobian ξ) hρ u = u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [potentialOperator_ae (displacementJacobian ξ) hρ u] with x hx
    simpa only [ξ,jacobian_stretchedLayeredDisplacement,Complex.ofReal_one,one_mul] using hx
  rw [h E k]
  have hPair (u v : FormVector k) :
      weakForm (stretchedLayeredPushedField ψ d A) v u +
          inner ℂ v.val ((-(E : ℂ) • potentialOperator (displacementJacobian ξ) hρ) u.val) = 0 ↔
        weakForm (stretchedLayeredPushedField ψ d A) v u = (E : ℂ)*inner ℂ v.val u.val := by
    have hValue :
        (-(E : ℂ) • potentialOperator (displacementJacobian ξ) hρ) u.val = (-(E : ℂ)) • u.val := by
      change (-(E : ℂ)) • potentialOperator (displacementJacobian ξ) hρ u.val = (-(E : ℂ)) • u.val
      rw [hI]
    rw [hValue,inner_smul_right,neg_mul,← sub_eq_add_neg,sub_eq_zero]
  simp only [Present,PresentWithPotential,Complex.ofReal_zero,zero_mul,hPair]

end PeriodicAcoustic.Class70
