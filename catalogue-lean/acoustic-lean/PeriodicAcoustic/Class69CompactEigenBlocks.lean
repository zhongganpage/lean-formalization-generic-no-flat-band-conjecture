import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Choosing a finite-dimensional symmetric eigenbasis inside each
nonzero eigenspace of an injective compact symmetric operator preserves
completeness. The second operator need only act in those eigenspaces. -/

noncomputable section

open Module.End
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

section CompactBlocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev CompactEigenvalue := {μ : ℂ // μ ≠ 0}

abbrev CompactEigenBlock (T : H →L[ℂ] H) (μ : CompactEigenvalue) :=
  eigenspace T.toLinearMap μ.val

/-- Independent symmetric diagonalization within nonzero compact
eigenspaces yields a complete family in the ambient Hilbert space. -/
theorem exists_complete_compactEigenBlock_basis
    (T : H →L[ℂ] H) (hC : IsCompactOperator T) (hS : T.toLinearMap.IsSymmetric)
    (hInject : Function.Injective T)
    (K : ∀ μ : CompactEigenvalue, Module.End ℂ (CompactEigenBlock T μ))
    (hK : ∀ μ, (K μ).IsSymmetric) :
    ∃ (b : ∀ μ : CompactEigenvalue,
        OrthonormalBasis (Fin (Module.finrank ℂ (CompactEigenBlock T μ))) ℂ (CompactEigenBlock T μ))
      (e : ∀ μ : CompactEigenvalue, Fin (Module.finrank ℂ (CompactEigenBlock T μ)) → ℝ),
      (∀ μ i, K μ (b μ i) = (e μ i:ℂ) • b μ i) ∧
      ∀ x : H, (∀ μ i, inner ℂ (b μ i : H) x = 0) → x = 0 := by
  let _ (μ : CompactEigenvalue) : FiniteDimensional ℂ (CompactEigenBlock T μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hC μ.val μ.property
  let b (μ : CompactEigenvalue) := (hK μ).eigenvectorBasis rfl
  let e (μ : CompactEigenvalue) := (hK μ).eigenvalues rfl
  refine ⟨b,e,fun μ i => (hK μ).apply_eigenvectorBasis rfl i,?_⟩
  intro x hx
  have hX (μ : ℂ) : x ∈ (eigenspace T.toLinearMap μ)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    by_cases hμ : μ = 0
    · have hTv : T v = 0 := by
        have ht := mem_eigenspace_iff.mp hv
        change T v = μ • v at ht
        simpa only [hμ,zero_smul] using ht
      have hv0 : v = 0 := hInject (hTv.trans (map_zero _).symm)
      rw [hv0,inner_zero_left]
    · let m : CompactEigenvalue := ⟨μ,hμ⟩
      let w : CompactEigenBlock T m := ⟨v,hv⟩
      have hSum := congrArg (fun u : CompactEigenBlock T m => (u:H)) ((b m).sum_repr w)
      change ((↑(∑ i, (b m).repr w i • b m i)):H) = v at hSum
      rw [← hSum]
      simp only [Submodule.coe_sum,Submodule.coe_smul,sum_inner,inner_smul_left,hx,
        mul_zero,Finset.sum_const_zero]
  have hxx : x ∈ (⨆ μ : ℂ, eigenspace T.toLinearMap μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal,Submodule.mem_iInf]
    exact hX
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hC hS] at hxx
  exact hxx

end CompactBlocks

end PeriodicAcoustic.Class69

