import PeriodicAcoustic.RationalWeightedGram
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Existence of exact rational congruence witnesses, including singular
positive semidefinite comparisons. -/

open Matrix Module
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric rational quadratic form admits an exact rational congruence
to a diagonal. Nonnegativity on rational vectors gives nonnegative pivots. -/
theorem exists_nonnegative_rationalFactor (A : Matrix ι ι ℚ) (hsymm : A.IsSymm)
    (hpos : ∀ x : ι → ℚ, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    ∃ c : RationalFactor ι, c.passes A = true ∧ ∀ i, 0 ≤ c.pivots i := by
  classical
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := A.toBilin'
  have hB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hsymm
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  let p : Fin (Module.finrank ℚ (ι → ℚ)) ≃ ι := Fintype.equivOfCardEq (by simp [Module.finrank_fintype_fun_eq_card])
  let b := v.reindex p
  let e := b.equivFun
  let U := LinearMap.toMatrix' e.symm.toLinearMap
  let T := LinearMap.toMatrix' e.toLinearMap
  let d i := B (b i) (b i)
  have hdiag : Uᵀ * A * U = diagonal d := by
    have hA : LinearMap.toMatrix₂' ℚ B = A := LinearMap.toMatrix'_toLinearMap₂' A
    conv_lhs => rw [← hA, ← LinearMap.toMatrix₂'_compl₁₂]
    ext i j
    have hsingle (k : ι) : e.symm.toLinearMap (Pi.single k (1 : ℚ)) = b k := by
      simp [e, Basis.equivFun_symm_apply]
    rw [LinearMap.toMatrix₂'_apply,LinearMap.compl₁₂_apply,hsingle,hsingle]
    by_cases h : i = j
    · subst j
      simp [d]
    · rw [diagonal_apply_ne _ h]
      simpa only [b,Basis.reindex_apply,Function.onFun] using hv (fun he => h (p.symm.injective he))
  have hUT : U * T = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hc : A = Tᵀ * diagonal d * T := calc
    A = (U * T)ᵀ * A * (U * T) := by rw [hUT,transpose_one,one_mul,mul_one]
    _ = Tᵀ * (Uᵀ * A * U) * T := by simp only [transpose_mul,mul_assoc]
    _ = _ := by rw [hdiag]
  refine ⟨⟨T,U,d⟩, decide_eq_true ⟨hUT,hc⟩, fun i => ?_⟩
  simpa only [d,B,Matrix.toBilin'_apply'] using hpos (b i)

end PeriodicAcoustic.Inertia
