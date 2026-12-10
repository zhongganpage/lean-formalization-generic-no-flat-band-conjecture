import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod

/-! Elimination of an invertible exterior block. The algebraic kernel
equivalence allows different exterior trial and test spaces. Only the
low block needs a finite-dimensional hypothesis for the determinant test. -/

namespace PeriodicAcoustic.Schur

variable {R X X' Y Z : Type*} [CommRing R]
  [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

/-- The coupled map sends (x,y) to (Ax+By,Cx+Dy). -/
def block (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z) (D : Y ≃ₗ[R] Z) :
    (X × Y) →ₗ[R] X' × Z :=
  (A.coprod B).prod (C.coprod D.toLinearMap)

/-- The effective low-mode map after solving the exterior equation. -/
def complement (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z) (D : Y ≃ₗ[R] Z) :
    X →ₗ[R] X' :=
  A - B.comp (D.symm.toLinearMap.comp C)

theorem mem_kernel_iff (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z)
    (D : Y ≃ₗ[R] Z) (x : X) (y : Y) :
    (x, y) ∈ (block A B C D).ker ↔
      x ∈ (complement A B C D).ker ∧ y = -(D.symm (C x)) := by
  constructor
  · intro hv
    have h₁ : A x + B y = 0 := congrArg Prod.fst (show block A B C D (x,y) = 0 from hv)
    have h₂ : C x + D y = 0 := congrArg Prod.snd (show block A B C D (x,y) = 0 from hv)
    have hy : y = -(D.symm (C x)) := by
      apply D.injective
      rw [map_neg, D.apply_symm_apply, eq_neg_iff_add_eq_zero, add_comm]
      exact h₂
    refine ⟨?_, hy⟩
    rw [hy, map_neg, ← sub_eq_add_neg] at h₁
    exact h₁
  · rintro ⟨hx, rfl⟩
    apply Prod.ext
    · change A x + B (-D.symm (C x)) = 0
      rw [map_neg, ← sub_eq_add_neg]
      exact hx
    · change C x + D (-D.symm (C x)) = 0
      simp

/-- Projection onto the low component gives a linear equivalence of kernels.
Its inverse reconstructs the exterior component as -D⁻¹Cx. -/
def kernelEquiv (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z) (D : Y ≃ₗ[R] Z) :
    (block A B C D).ker ≃ₗ[R] (complement A B C D).ker where
  toFun v := ⟨v.val.1, ((mem_kernel_iff A B C D _ _).mp v.property).1⟩
  invFun x := ⟨(x.val, -(D.symm (C x.val))), (mem_kernel_iff A B C D _ _).mpr ⟨x.property, rfl⟩⟩
  left_inv v := Subtype.ext (Prod.ext rfl (((mem_kernel_iff A B C D _ _).mp v.property).2.symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem kernel_finrank_eq (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z)
    (D : Y ≃ₗ[R] Z) :
    Module.finrank R (block A B C D).ker = Module.finrank R (complement A B C D).ker :=
  (kernelEquiv A B C D).finrank_eq

theorem kernel_ne_bot_iff (A : X →ₗ[R] X') (B : Y →ₗ[R] X') (C : X →ₗ[R] Z)
    (D : Y ≃ₗ[R] Z) :
    (block A B C D).ker ≠ ⊥ ↔ (complement A B C D).ker ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  constructor <;> intro h
  · let := h
    exact (kernelEquiv A B C D).injective.nontrivial
  · let := h
    exact (kernelEquiv A B C D).symm.injective.nontrivial

/-- A finite free low space over a domain suffices; the exterior space is unrestricted. -/
theorem kernel_ne_bot_iff_det_eq_zero [IsDomain R] [Module.Free R X] [Module.Finite R X]
    (A : X →ₗ[R] X) (B : Y →ₗ[R] X) (C : X →ₗ[R] Z) (D : Y ≃ₗ[R] Z) :
    (block A B C D).ker ≠ ⊥ ↔ (complement A B C D).det = 0 :=
  (kernel_ne_bot_iff A B C D).trans LinearMap.det_eq_zero_iff_ker_ne_bot.symm

theorem exists_nonzero_solution_iff_det_eq_zero [IsDomain R] [Module.Free R X] [Module.Finite R X]
    (A : X →ₗ[R] X) (B : Y →ₗ[R] X) (C : X →ₗ[R] Z) (D : Y ≃ₗ[R] Z) :
    (∃ v : X × Y, v ≠ 0 ∧ block A B C D v = 0) ↔ (complement A B C D).det = 0 := by
  rw [← kernel_ne_bot_iff_det_eq_zero A B C D, Submodule.ne_bot_iff]
  simp only [LinearMap.mem_ker, and_comm]

end PeriodicAcoustic.Schur
