import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The velocity is invertible on the complement of its kernel. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark149

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem mapsTo_kernel_orthogonal (J : Module.End ℂ V) (hJ : J.IsSymmetric)
    (x : V) : J x ∈ J.kerᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← hJ, LinearMap.mem_ker.mp hu, inner_zero_left]

/-- The Hermitian velocity preserves the orthogonal complement of its radical. -/
def kernelOrthogonalVelocity (J : Module.End ℂ V) (hJ : J.IsSymmetric) :
    Module.End ℂ (J.kerᗮ) where
  toFun x := ⟨J x, mapsTo_kernel_orthogonal J hJ x⟩
  map_add' x y := Subtype.ext (map_add J (x : V) (y : V))
  map_smul' a x := Subtype.ext (map_smul J a (x : V))

theorem kernelOrthogonalVelocity_injective (J : Module.End ℂ V) (hJ : J.IsSymmetric) :
    Function.Injective (kernelOrthogonalVelocity J hJ) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hKer : (x : V) ∈ J.ker := by
    apply LinearMap.mem_ker.mpr
    exact congrArg Subtype.val hx
  have hOrth := (Submodule.mem_orthogonal J.ker (x : V)).mp x.property x hKer
  exact Subtype.ext (inner_self_eq_zero.mp hOrth)

theorem kernelOrthogonalVelocity_isUnit (J : Module.End ℂ V) (hJ : J.IsSymmetric)
    [FiniteDimensional ℂ V] :
    IsUnit (kernelOrthogonalVelocity J hJ) := by
  let T := kernelOrthogonalVelocity J hJ
  let e := LinearEquiv.ofBijective T ⟨kernelOrthogonalVelocity_injective J hJ,
    LinearMap.injective_iff_surjective.mp (kernelOrthogonalVelocity_injective J hJ)⟩
  have hLeft : e.toLinearMap * e.symm.toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  have hRight : e.symm.toLinearMap * e.toLinearMap = 1 := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, hLeft, hRight⟩, rfl⟩

theorem kernelOrthogonalVelocity_toMatrix_isUnit (J : Module.End ℂ V)
    (hJ : J.IsSymmetric) [FiniteDimensional ℂ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (J.kerᗮ)) :
    IsUnit (LinearMap.toMatrix b b (kernelOrthogonalVelocity J hJ)) :=
  (kernelOrthogonalVelocity_isUnit J hJ).map (LinearMap.toMatrixAlgEquiv b).toMonoidHom

end PeriodicAcoustic.Remark149
