import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! In the finite Hermitian Schur matrix of Class 47, rank at most one
forces the exact relations between its distinguished pivot and the
remaining block. -/

noncomputable section

open scoped ComplexConjugate

namespace PeriodicAcoustic.Class47

variable {ι : Type*} [Fintype ι]

/-- Each minor incident to the distinguished pivot vanishes under the
local rank-one hypothesis. A zero pivot therefore forces the entire
off-diagonal part of its column to vanish. -/
theorem rankOneSchur_pivot (S : Matrix (Option ι) (Option ι) ℂ)
    (hH : S.IsHermitian) (hrank : S.rank ≤ 1) :
    (∀ i j : ι, S none none * S (some i) (some j) =
      S (some i) none * conj (S (some j) none)) ∧
    (S none none = 0 → ∀ i : ι, S (some i) none = 0) := by
  have hminor (i j : ι) :
      S none none * S (some i) (some j) = S (some i) none * conj (S (some j) none) := by
    let r (i : ι) : Fin 2 → Option ι := ![none, some i]
    let T := S.submatrix (r i) (r j)
    have hT : T.rank ≤ 1 := (Matrix.rank_submatrix_le S (r i) (r j)).trans hrank
    have hdet : T.det = 0 := by
      by_contra h
      rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hT
      omega
    have hstar : S none (some j) = conj (S (some j) none) := (hH.apply none (some j)).symm
    rw [Matrix.det_fin_two] at hdet
    simpa only [T, Matrix.submatrix_apply, r, Matrix.cons_val_zero, Matrix.cons_val_one,
      hstar, sub_eq_zero, mul_comm (conj (S (some j) none))] using hdet
  refine ⟨hminor, fun hzero i => ?_⟩
  have h := hminor i i
  have hm : S (some i) none * conj (S (some i) none) = 0 := by
    simpa only [hzero, zero_mul] using h.symm
  rcases mul_eq_zero.mp hm with h | h
  · exact h
  · simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) h

/-- At each nonzero pivot the remaining Hermitian block is exactly
the rank-one outer product scaled by that same pivot. -/
theorem rankOneSchur_outerProduct (S : Matrix (Option ι) (Option ι) ℂ)
    (hH : S.IsHermitian) (hrank : S.rank ≤ 1)
    (hA : S none none ≠ 0) (w : ι → ℂ)
    (hW : ∀ i, S (some i) none = S none none * w i) :
    ∀ i j, S (some i) (some j) = S none none * w i * conj (w j) := by
  intro i j
  apply mul_left_cancel₀ hA
  have hReal : conj (S none none) = S none none := hH.apply none none
  rw [(rankOneSchur_pivot S hH hrank).1, hW i, hW j, map_mul, hReal]
  ring

end PeriodicAcoustic.Class47
