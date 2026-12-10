import PeriodicAcoustic.Class63FiniteRowsSection
import PeriodicAcoustic.Class63LiteralStencilOperators

/-! The finite kinetic diagonal and its graph normalization on exactly
the same coordinates as the source lift. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

variable {ι α : Type*} [Fintype ι]

def finiteRowsDiagonalLinear (S : Finset α) (w : α → ℂ) :
    SectionCoordinates ι S →ₗ[ℂ] SectionCoordinates ι S where
  toFun x := WithLp.toLp 2 fun j => w j.2.val*x j
  map_add' x y := by
    apply PiLp.ext
    intro j
    change w j.2.val*(x j+y j) = w j.2.val*x j+w j.2.val*y j
    rw [mul_add]
  map_smul' c x := by
    apply PiLp.ext
    intro j
    change w j.2.val*(c*x j) = c*(w j.2.val*x j)
    rw [mul_left_comm]

def finiteRowsDiagonal (S : Finset α) (w : α → ℂ) :
    SectionCoordinates ι S →L[ℂ] SectionCoordinates ι S :=
  (finiteRowsDiagonalLinear S w).toContinuousLinearMap

theorem finiteRowsDiagonal_apply (S : Finset α) (w : α → ℂ)
    (x : SectionCoordinates ι S) (j : ι × {m // m ∈ S}) :
    finiteRowsDiagonal S w x j = w j.2.val*x j := rfl

def finiteRowsDiagonalEquiv (S : Finset α) (w : α → ℂ) (hw : ∀ m, w m ≠ 0) :
    SectionCoordinates ι S ≃L[ℂ] SectionCoordinates ι S :=
  ({ finiteRowsDiagonalLinear S w with
    invFun := finiteRowsDiagonalLinear S (fun m => (w m)⁻¹)
    left_inv := fun x => by
      apply PiLp.ext
      intro j
      change (w j.2.val)⁻¹*(w j.2.val*x j) = x j
      rw [← mul_assoc,inv_mul_cancel₀ (hw j.2.val),one_mul]
    right_inv := fun x => by
      apply PiLp.ext
      intro j
      change w j.2.val*((w j.2.val)⁻¹*x j) = x j
      rw [← mul_assoc,mul_inv_cancel₀ (hw j.2.val),one_mul] } :
      SectionCoordinates ι S ≃ₗ[ℂ] SectionCoordinates ι S).toContinuousLinearEquiv

theorem finiteRowsDiagonalEquiv_apply (S : Finset α) (w : α → ℂ) (hw : ∀ m, w m ≠ 0)
    (x : SectionCoordinates ι S) (j : ι × {m // m ∈ S}) :
    finiteRowsDiagonalEquiv S w hw x j = w j.2.val*x j := rfl

theorem finiteRowsDiagonalEquiv_symm_apply (S : Finset α) (w : α → ℂ) (hw : ∀ m, w m ≠ 0)
    (x : SectionCoordinates ι S) (j : ι × {m // m ∈ S}) :
    (finiteRowsDiagonalEquiv S w hw).symm x j = (w j.2.val)⁻¹*x j := rfl

end PeriodicAcoustic.Class63

