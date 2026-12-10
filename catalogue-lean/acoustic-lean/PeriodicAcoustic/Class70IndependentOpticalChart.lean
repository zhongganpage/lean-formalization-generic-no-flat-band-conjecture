import PeriodicAcoustic.AxialOpticalDisplacement
import PeriodicAcoustic.DisplacementDifferential

/-! The two marked angular charts in Class 70, including their physical
Jacobian in the original three-dimensional lattice coordinates. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff BigOperators Matrix

namespace PeriodicAcoustic.Class70

def angularCoordinateLift (F : Fin 2 → ℝ → ℝ) (x : Phase) : Phase :=
  fun i => Fin.cases (x 0) (fun j => F j (x j.succ)) i

private theorem angularCoordinateLift_smooth (F : Fin 2 → ℝ → ℝ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) : ContDiff ℝ ∞ (angularCoordinateLift F) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_apply ℝ ℝ (0 : Fin 3)
  · exact (hF j).comp (contDiff_apply ℝ ℝ j.succ)

private theorem angularCoordinateLift_equivariant (F : Fin 2 → ℝ → ℝ)
    (hF : ∀ i x (n : ℤ), F i (x+n) = F i x+n) : LatticeEquivariant (angularCoordinateLift F) := by
  intro n x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change F j ((n j.succ : ℝ)+x j.succ) = (n j.succ : ℝ)+F j (x j.succ)
    rw [add_comm (n j.succ : ℝ),hF,add_comm]

private theorem angularCoordinateLift_left {F G : Fin 2 → ℝ → ℝ}
    (h : ∀ j, Function.LeftInverse (G j) (F j)) :
    Function.LeftInverse (angularCoordinateLift G) (angularCoordinateLift F) := by
  intro x
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact h j (x j.succ)

private theorem angularCoordinateLift_matrix
    (F J : Fin 2 → ℝ → ℝ) (hF : ∀ j x, HasDerivAt (F j) (J j x) x)
    (x : Phase) :
    (fderiv ℝ (angularCoordinateLift F) x).toLinearMap.toMatrix' =
      Matrix.diagonal (fun i : Fin 3 => Fin.cases 1 (fun j => J j (x j.succ)) i) := by
  let d (i : Fin 3) : ℝ := Fin.cases 1 (fun j => J j (x j.succ)) i
  let L (i : Fin 3) : Phase →L[ℝ] ℝ := d i • ContinuousLinearMap.proj i
  have hder : HasFDerivAt (angularCoordinateLift F) (ContinuousLinearMap.pi L) x := by
    apply hasFDerivAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [angularCoordinateLift,L,d,Fin.cases_zero,one_smul] using
        hasFDerivAt_apply (0 : Fin 3) x (𝕜 := ℝ)
    · exact (hF j (x j.succ)).comp_hasFDerivAt x (hasFDerivAt_apply j.succ x)
  rw [hder.fderiv]
  ext i j
  rw [LinearMap.toMatrix'_apply,Matrix.diagonal_apply]
  change d i * (Pi.single j (1 : ℝ) : Phase) i = _
  by_cases hij : i = j <;> simp [hij,d]

structure AngularOpticalDisplacement {J : Fin 2 → ℝ → ℝ}
    (C : ∀ i, AxialOpticalChart (J i)) where
  forward : Fin 3 → Cell → ℝ
  inverse : Fin 3 → Cell → ℝ
  smooth_forward : SmoothDisplacement forward
  smooth_inverse : SmoothDisplacement inverse
  forward_lift : displacementLift forward = angularCoordinateLift (fun i => (C i).map)
  inverse_lift : displacementLift inverse = angularCoordinateLift (fun i => (C i).map.symm)
  left : Function.LeftInverse (displacementLift inverse) (displacementLift forward)
  right : Function.RightInverse (displacementLift inverse) (displacementLift forward)
  matrix_lift : ∀ x : Phase,
    displacementMatrix forward (torusProjection x) =
      Matrix.diagonal (fun i : Fin 3 => Fin.cases 1 (fun j => J j (x j.succ)) i)
  inverse_matrix_lift : ∀ x : Phase,
    displacementMatrix inverse (torusProjection x) =
      Matrix.diagonal (fun i : Fin 3 => Fin.cases 1
        (fun j => (J j ((C j).map.symm (x j.succ)))⁻¹) i)

def angularOpticalDisplacements {J : Fin 2 → ℝ → ℝ} (C : ∀ i, AxialOpticalChart (J i))
    (hJ : ∀ i x, 0 < J i x) : AngularOpticalDisplacement C := by
  let F : Fin 2 → ℝ → ℝ := fun i => (C i).map
  let G : Fin 2 → ℝ → ℝ := fun i => (C i).map.symm
  let hf := exists_displacement_of_equivariant _ (angularCoordinateLift_smooth F (fun i => (C i).forward_smooth))
    (angularCoordinateLift_equivariant F (fun i => (C i).forward_add_int))
  let hg := exists_displacement_of_equivariant _ (angularCoordinateLift_smooth G (fun i => (C i).inverse_smooth))
    (angularCoordinateLift_equivariant G (fun i => (C i).inverse_add_int))
  let χ := hf.choose
  let ψ := hg.choose
  have hχ : SmoothDisplacement χ := hf.choose_spec.1
  have hψ : SmoothDisplacement ψ := hg.choose_spec.1
  have hx : displacementLift χ = angularCoordinateLift F := hf.choose_spec.2
  have hy : displacementLift ψ = angularCoordinateLift G := hg.choose_spec.2
  refine ⟨χ,ψ,hχ,hψ,hx,hy,?_,?_,?_,?_⟩
  · rw [hx,hy]
    exact angularCoordinateLift_left (fun i => (C i).map.symm_apply_apply)
  · rw [hx,hy]
    exact angularCoordinateLift_left (fun i => (C i).map.apply_symm_apply)
  · intro x
    rw [← hχ.deriv_toMatrix,hx]
    exact angularCoordinateLift_matrix F J (fun i => (C i).deriv) x
  · intro x
    rw [← hψ.deriv_toMatrix,hy]
    exact angularCoordinateLift_matrix G (fun i z => (J i (G i z))⁻¹)
      (fun i z => (C i).inverse_deriv z (hJ i _).ne') x

namespace AngularOpticalDisplacement

variable {J : Fin 2 → ℝ → ℝ} {C : ∀ i, AxialOpticalChart (J i)}
variable (D : AngularOpticalDisplacement C)

theorem map_left : Function.LeftInverse (displacementMap D.inverse) (displacementMap D.forward) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,D.left]

theorem map_right : Function.RightInverse (displacementMap D.inverse) (displacementMap D.forward) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,D.right]

theorem map_forward_axial (x : Cell) : displacementMap D.forward x 0 = x 0 := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,D.forward_lift]
  rfl

theorem map_inverse_axial (x : Cell) : displacementMap D.inverse x 0 = x 0 := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,D.inverse_lift]
  rfl

theorem jacobian_lift (hJ : ∀ i x, 0 < J i x) (x : Phase) :
    displacementJacobian D.forward (torusProjection x) = J 0 (x 1) * J 1 (x 2) := by
  rw [displacementJacobian,D.matrix_lift,Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_two]
  change |1*(J 0 (x 1)*J 1 (x 2))| = _
  rw [one_mul,abs_of_pos (mul_pos (hJ 0 _) (hJ 1 _))]

end AngularOpticalDisplacement
end PeriodicAcoustic.Class70
