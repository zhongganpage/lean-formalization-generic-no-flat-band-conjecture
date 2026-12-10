import PeriodicAcoustic.AxialOpticalChart
import PeriodicAcoustic.MarkedCoordinates

/-! Extension of a one-dimensional optical coordinate to the physical torus.
Both transverse coordinates stay fixed. -/

noncomputable section
open Function Set
open scoped ContDiff
namespace PeriodicAcoustic

def axialCoordinateLift (g : ℝ → ℝ) (x : Phase) : Phase := fun i => if i = 0 then g (x 0) else x i

private theorem axialLift_smooth (g : ℝ → ℝ) (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (axialCoordinateLift g) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 0
  · simpa only [axialCoordinateLift,hi,ite_true,Function.comp_def] using h.comp (contDiff_apply ℝ ℝ (0 : Fin 3))
  · simpa only [axialCoordinateLift,hi,ite_false] using contDiff_apply ℝ ℝ i

private theorem axialLift_equivariant (g : ℝ → ℝ) (he : ∀ x : ℝ, ∀ n : ℤ, g (x+n)=g x+n) :
    LatticeEquivariant (axialCoordinateLift g) := by
  intro n x
  funext i
  by_cases hi : i = 0
  · subst i
    change (if (0 : Fin 3) = 0 then g ((n 0 : ℝ) + x 0) else _) = (n 0 : ℝ) + (if (0 : Fin 3)=0 then g (x 0) else _)
    simpa only [ite_true,add_comm (n 0 : ℝ)] using he (x 0) (n 0)
  · simp only [axialCoordinateLift,hi,ite_false,Pi.add_apply]

private theorem axialLift_left {f g : ℝ → ℝ} (hf : LeftInverse g f) :
    LeftInverse (axialCoordinateLift g) (axialCoordinateLift f) := by
  intro x
  funext i
  by_cases hi : i = 0
  · simpa only [axialCoordinateLift,hi,ite_true] using hf (x 0)
  · simp only [axialCoordinateLift,hi,ite_false]

private theorem axialLift_matrix {J : ℝ → ℝ} (C : AxialOpticalChart J) (x : Phase) (i j : Fin 3) :
    (fderiv ℝ (axialCoordinateLift C.map) x).toLinearMap.toMatrix' i j =
      if i = j then (if i = 0 then J (x 0) else 1) else 0 := by
  let d (i : Fin 3) := if i = 0 then J (x 0) else 1
  let L (i : Fin 3) : Phase →L[ℝ] ℝ := d i • ContinuousLinearMap.proj i
  have hder : HasFDerivAt (axialCoordinateLift C.map) (ContinuousLinearMap.pi L) x := by
    apply hasFDerivAt_pi.mpr
    intro l
    by_cases hl : l = 0
    · subst l
      simpa only [axialCoordinateLift,L,d,ite_true,Function.comp_def] using
        (C.deriv (x 0)).comp_hasFDerivAt x (hasFDerivAt_apply (0 : Fin 3) x)
    · simpa only [axialCoordinateLift,L,d,hl,ite_false,one_smul] using hasFDerivAt_apply l x (𝕜 := ℝ)
  rw [hder.fderiv, LinearMap.toMatrix'_apply]
  change d i * (Pi.single j (1 : ℝ) : Phase) i = _
  by_cases hij : i = j <;> simp [hij,d]

structure AxialOpticalDisplacement {J : ℝ → ℝ} (C : AxialOpticalChart J) (Jcell : Cell → ℝ) where
  χ : Fin 3 → Cell → ℝ
  ψ : Fin 3 → Cell → ℝ
  smooth_forward : SmoothDisplacement χ
  smooth_inverse : SmoothDisplacement ψ
  forward_lift : displacementLift χ = axialCoordinateLift C.map
  inverse_lift : displacementLift ψ = axialCoordinateLift C.map.symm
  left : LeftInverse (displacementLift ψ) (displacementLift χ)
  right : RightInverse (displacementLift ψ) (displacementLift χ)
  matrix : ∀ x i j, displacementMatrix χ x i j = if i = j then (if i = 0 then Jcell x else 1) else 0
  jacobian : ∀ x, displacementJacobian χ x = Jcell x
  transverse : ∀ x : Cell, ∀ i : Fin 3, i ≠ 0 → displacementMap χ x i = x i
  inverse_transverse : ∀ x : Cell, ∀ i : Fin 3, i ≠ 0 → displacementMap ψ x i = x i

private theorem axialLift_transverse {χ : Fin 3 → Cell → ℝ} {f : ℝ → ℝ}
    (he : displacementLift χ = axialCoordinateLift f) (x : Cell) (i : Fin 3) (hi : i ≠ 0) :
    displacementMap χ x i = x i := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,he]
  simp only [torusProjection,axialCoordinateLift,hi,ite_false]

/-- Construct the smooth forward and inverse displacements and compute the
actual torus Jacobian in the existing physical coordinate convention. -/
def AxialOpticalChart.displacements {J : ℝ → ℝ} (C : AxialOpticalChart J) (Jcell : Cell → ℝ)
    (hdesc : ∀ y : Phase, Jcell (torusProjection y) = J (y 0)) (hpos : ∀ t, 0 < J t) :
    AxialOpticalDisplacement C Jcell := by
  let hf := exists_displacement_of_equivariant _ (axialLift_smooth _ C.forward_smooth)
    (axialLift_equivariant _ C.forward_add_int)
  let hg := exists_displacement_of_equivariant _ (axialLift_smooth _ C.inverse_smooth)
    (axialLift_equivariant _ C.inverse_add_int)
  let χ := hf.choose
  let ψ := hg.choose
  have hχ : SmoothDisplacement χ := hf.choose_spec.1
  have hψ : SmoothDisplacement ψ := hg.choose_spec.1
  have hx : displacementLift χ = axialCoordinateLift C.map := hf.choose_spec.2
  have hy : displacementLift ψ = axialCoordinateLift C.map.symm := hg.choose_spec.2
  have hmatrix (x : Cell) (i j : Fin 3) :
      displacementMatrix χ x i j = if i = j then (if i = 0 then Jcell x else 1) else 0 := by
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [← hχ.deriv_toMatrix,hx,hdesc]
    exact axialLift_matrix C y i j
  have hdet (x : Cell) : displacementJacobian χ x = Jcell x := by
    have he : displacementMatrix χ x = Matrix.diagonal (fun i : Fin 3 => if i=0 then Jcell x else 1) := by
      ext i j
      rw [hmatrix,Matrix.diagonal_apply]
    rw [displacementJacobian,he,Matrix.det_diagonal,Fin.prod_univ_three]
    have hp : 0 < Jcell x := by obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x; rw [hdesc]; exact hpos _
    simp [abs_of_pos hp]
  refine ⟨χ,ψ,hχ,hψ,hx,hy,?_,?_,hmatrix,hdet,axialLift_transverse hx,axialLift_transverse hy⟩
  · rw [hx,hy]; exact axialLift_left C.map.symm_apply_apply
  · rw [hx,hy]; exact axialLift_left C.map.apply_symm_apply

end PeriodicAcoustic
