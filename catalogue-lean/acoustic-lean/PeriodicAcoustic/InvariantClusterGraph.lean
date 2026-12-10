import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-! An invariant graph reduces all eigenvectors near an isolated eigenvalue to
the finite-dimensional cluster, through exact block triangularization. -/

namespace PeriodicAcoustic

variable {𝕜 X Y : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- If the graph of H is invariant, the residual y−Hx of a block eigenvector solves
the exterior eigenproblem for D−HB. Thus an injective shifted exterior forces y=Hx. -/
theorem invariantGraph_eigenvector_iff
    (A : X →ₗ[𝕜] X) (B : Y →ₗ[𝕜] X) (C : X →ₗ[𝕜] Y) (D : Y →ₗ[𝕜] Y) (H : X →ₗ[𝕜] Y)
    (hinv : ∀ x, C x + D (H x) = H (A x + B (H x)))
    (e : 𝕜) (hout : ∀ w, D w - H (B w) = e • w → w = 0) (x : X) (y : Y) :
    A x + B y = e • x ∧ C x + D y = e • y ↔
      A x + B (H x) = e • x ∧ y = H x := by
  constructor
  · rintro ⟨hx, hy⟩
    have hres : D (y - H x) - H (B (y - H x)) = e • (y - H x) := calc
      _ = (C x + D y) - (C x + D (H x)) - (H (B y) - H (B (H x))) := by
        simp only [map_sub]
        abel
      _ = e • y - H (A x + B y) := by
        rw [hy, hinv]
        simp only [map_add]
        abel
      _ = _ := by rw [hx, map_smul, smul_sub]
    have hxy := sub_eq_zero.mp (hout _ hres)
    exact ⟨hxy ▸ hx, hxy⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, by rw [hinv, hx, map_smul]⟩

/-- Near a finite cluster the full block has an eigenvalue exactly when the
compressed map A+B H has that eigenvalue. The exterior may be infinite-dimensional. -/
theorem invariantGraph_exists_eigenvector_iff
    (A : X →ₗ[𝕜] X) (B : Y →ₗ[𝕜] X) (C : X →ₗ[𝕜] Y) (D : Y →ₗ[𝕜] Y) (H : X →ₗ[𝕜] Y)
    (hinv : ∀ x, C x + D (H x) = H (A x + B (H x)))
    (e : 𝕜) (hout : ∀ w, D w - H (B w) = e • w → w = 0) :
    (∃ x y, (x,y) ≠ (0,0) ∧ A x + B y = e • x ∧ C x + D y = e • y) ↔
      ∃ x ≠ 0, A x + B (H x) = e • x := by
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    obtain ⟨he, rfl⟩ := (invariantGraph_eigenvector_iff A B C D H hinv e hout x y).mp ⟨hx, hy⟩
    exact ⟨x, fun hz => hxy (by simp [hz]), he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, H x, fun h => hx (congrArg Prod.fst h),
      (invariantGraph_eigenvector_iff A B C D H hinv e hout x (H x)).mpr ⟨he, rfl⟩⟩

end PeriodicAcoustic
