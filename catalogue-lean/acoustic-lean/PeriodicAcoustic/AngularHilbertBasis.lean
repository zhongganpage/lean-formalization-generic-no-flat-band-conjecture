import PeriodicAcoustic.AngularBlockAlgebra
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Assemble the joint angular basis throughout the Hilbert fibre. -/

noncomputable section

open scoped Function ComplexInnerProductSpace

namespace PeriodicAcoustic.AngularBlocks

abbrev JointBlockIndices {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : I → Module.End ℂ H) := Σ χ : I → ℂ, Fin (Module.finrank ℂ (jointSubspace T χ))

set_option maxHeartbeats 600000 in
/-- Use the orthogonal, dense reference eigenspace decomposition to assemble
one Hilbert basis of eigenvectors common to all the angular quantizations.
The operators only need to act on their finite-dimensional reference blocks. -/
theorem exists_joint_hilbert_basis
    {H R I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : R → Submodule ℂ H) [∀ r, FiniteDimensional ℂ (V r)]
    (hOrth : OrthogonalFamily ℂ (fun r => V r) fun r => (V r).subtypeₗᵢ)
    (hDense : (⨆ r, V r).topologicalClosure = ⊤)
    (T : ∀ r, I → Module.End ℂ (V r)) (hT : ∀ r i, (T r i).IsSymmetric)
    (hComm : ∀ r, Pairwise (Commute on T r)) :
    ∃ B : HilbertBasis (Σ r, JointBlockIndices (T r)) ℂ H,
      ∀ j, ∃ (x : V j.1) (χ : I → ℂ), B j = x ∧ ∀ i, T j.1 i x = χ i • x := by
  classical
  let W (r : R) := jointSubspace (T r)
  have hInternal (r : R) : DirectSum.IsInternal (W r) :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute (hT r) (hComm r)
  have hBlocks (r : R) : OrthogonalFamily ℂ (fun χ => W r χ) fun χ => (W r χ).subtypeₗᵢ :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (hT r)
  let b₀ (r : R) (χ : I → ℂ) := stdOrthonormalBasis ℂ (W r χ)
  let b (r : R) : Module.Basis (JointBlockIndices (T r)) ℂ (V r) :=
    (hInternal r).collectedBasis (fun χ => (b₀ r χ).toBasis)
  have hb (r : R) : Orthonormal ℂ (b r) := by
    rw [orthonormal_iff_ite]
    rintro ⟨χ, a⟩ ⟨ψ, c⟩
    simp only [b, DirectSum.IsInternal.collectedBasis_coe, OrthonormalBasis.coe_toBasis]
    by_cases h : χ = ψ
    · subst ψ
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      change inner ℂ (b₀ r χ a) (b₀ r χ c) = _
      exact orthonormal_iff_ite.mp (b₀ r χ).orthonormal a c
    · have hne : (⟨χ, a⟩ : JointBlockIndices (T r)) ≠ ⟨ψ, c⟩ :=
        fun he => h (congrArg Sigma.fst he)
      simp only [hne, ite_false]
      exact hBlocks r h (b₀ r χ a) (b₀ r ψ c)
  let v (j : Σ r, JointBlockIndices (T r)) : H := b j.1 j.2
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨r, a⟩ ⟨s, b'⟩
    by_cases h : r = s
    · subst s
      simp only [v, Sigma.mk.injEq, heq_eq_eq, true_and]
      change inner ℂ (b r a) (b r b') = _
      exact orthonormal_iff_ite.mp (hb r) a b'
    · have hne : (⟨r, a⟩ : Σ r, JointBlockIndices (T r)) ≠ ⟨s, b'⟩ :=
        fun he => h (congrArg Sigma.fst he)
      simp only [hne, ite_false]
      exact hOrth h (b r a) (b s b')
  have hSpan (r : R) : V r ≤ Submodule.span ℂ (Set.range v) := by
    let S := Submodule.span ℂ (Set.range v)
    have hle : Submodule.span ℂ (Set.range (b r)) ≤ S.comap (V r).subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨⟨r, a⟩, rfl⟩
    rw [(b r).span_eq] at hle
    intro x hx
    exact hle (show (⟨x, hx⟩ : V r) ∈ (⊤ : Submodule ℂ (V r)) from trivial)
  have hCover : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [← hDense]
    exact Submodule.topologicalClosure_mono (iSup_le hSpan)
  refine ⟨HilbertBasis.mk hv hCover, fun j => ?_⟩
  let χ := j.2.1
  refine ⟨b j.1 j.2, χ, congrFun (HilbertBasis.coe_mk hv hCover) j, fun i => ?_⟩
  have hj : b j.1 j.2 ∈ W j.1 χ :=
    (hInternal j.1).collectedBasis_mem (fun χ => (b₀ j.1 χ).toBasis) j.2
  exact Module.End.mem_eigenspace_iff.mp (iInf_le (fun k => Module.End.eigenspace (T j.1 k) (χ k)) i hj)

end PeriodicAcoustic.AngularBlocks

