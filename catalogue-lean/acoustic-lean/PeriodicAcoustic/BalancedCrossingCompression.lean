import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Exact two-state elimination on the zero diagonal surface of a balanced crossing. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark154

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev companion (h : H) : Submodule ℂ H := (ℂ ∙ h)ᗮ

/-- On the zero surface the original state has zero diagonal and coupling `h` to the companions. -/
def zeroSurfaceBlock (h : H) (D : H →ₗ[ℂ] H) : (ℂ × H) →ₗ[ℂ] (ℂ × H) where
  toFun x := (inner ℂ h x.2, x.1 • h + D x.2)
  map_add' x y := by
    apply Prod.ext
    · exact inner_add_right _ _ _
    · simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · exact inner_smul_right _ _ _
    · change (c * x.1) • h + D (c • x.2) = c • (x.1 • h + D x.2)
      rw [mul_smul, map_smul, smul_add]

private theorem block_ker_parts (h : H) (D : H →ₗ[ℂ] H) (x : (zeroSurfaceBlock h D).ker) :
    x.val.2 ∈ companion h ∧ x.val.1 • h + D x.val.2 = 0 := by
  have hx : zeroSurfaceBlock h D x.val = 0 := x.property
  exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (congrArg Prod.fst hx), congrArg Prod.snd hx⟩

variable [CompleteSpace H]

def companionCompression (h : H) (D : H →ₗ[ℂ] H) : companion h →ₗ[ℂ] companion h :=
  (companion h).orthogonalProjectionOnto.toLinearMap.comp (D.comp (companion h).subtype)

omit [CompleteSpace H] in
private theorem coupling_proj_zero (h : H) : (companion h).orthogonalProjectionOnto h = 0 := by
  apply (companion h).orthogonalProjectionOnto_eq_zero_iff.mpr
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self h)

omit [CompleteSpace H] in
private theorem comp_ker_of_block (h : H) (D : H →ₗ[ℂ] H) (x : (zeroSurfaceBlock h D).ker) :
    (⟨x.val.2, (block_ker_parts h D x).1⟩ : companion h) ∈ (companionCompression h D).ker := by
  apply LinearMap.mem_ker.mpr
  change (companion h).orthogonalProjectionOnto (D x.val.2) = 0
  have hx := congrArg (companion h).orthogonalProjectionOnto (block_ker_parts h D x).2
  simpa only [map_add, map_smul, map_zero, coupling_proj_zero, smul_zero, zero_add] using hx

private def blockKernelProjection (h : H) (D : H →ₗ[ℂ] H) :
    (zeroSurfaceBlock h D).ker →ₗ[ℂ] (companionCompression h D).ker where
  toFun x := ⟨⟨x.val.2, (block_ker_parts h D x).1⟩, comp_ker_of_block h D x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Removing the original state and the coupled direction gives an exact linear equivalence
of the full kernel with the kernel of the orthogonal compression. -/
def zeroSurfaceKernelEquiv (h : H) (hh : h ≠ 0) (D : H →ₗ[ℂ] H) :
    (zeroSurfaceBlock h D).ker ≃ₗ[ℂ] (companionCompression h D).ker :=
  LinearEquiv.ofBijective (blockKernelProjection h D) (by
    constructor
    · intro x y hxy
      have h₂ : x.val.2 = y.val.2 := congrArg (fun z => (z.val : H)) hxy
      have h₁x := (block_ker_parts h D x).2
      have h₁y := (block_ker_parts h D y).2
      rw [h₂] at h₁x
      have hsm : x.val.1 • h = y.val.1 • h := add_right_cancel (h₁x.trans h₁y.symm)
      have h₁ : x.val.1 = y.val.1 := by
        have hs : (x.val.1 - y.val.1) • h = 0 := by rw [sub_smul, hsm, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hh)
      exact Subtype.ext (Prod.ext h₁ h₂)
    · intro y
      have hy : (companion h).orthogonalProjectionOnto (D y.val.val) = 0 := y.property
      have hp : D y.val.val ∈ (companion h)ᗮ := (companion h).orthogonalProjectionOnto_eq_zero_iff.mp hy
      have hc : D y.val.val ∈ ℂ ∙ h := by
        change D y.val.val ∈ (ℂ ∙ h)ᗮᗮ at hp
        rw [Submodule.orthogonal_orthogonal_eq_closure,
          Submodule.closed_of_finiteDimensional (ℂ ∙ h) |>.submodule_topologicalClosure_eq] at hp
        exact hp
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hc
      have hker : (-c, (y.val : H)) ∈ (zeroSurfaceBlock h D).ker := by
        apply LinearMap.mem_ker.mpr
        apply Prod.ext
        · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.val.property
        · change (-c) • h + D y.val.val = 0
          rw [← hc, neg_smul, neg_add_cancel]
      exact ⟨⟨(-c, (y.val : H)), hker⟩, rfl⟩)

theorem zeroSurfaceKernel_finrank (h : H) (hh : h ≠ 0) (D : H →ₗ[ℂ] H) :
    Module.finrank ℂ (zeroSurfaceBlock h D).ker = Module.finrank ℂ (companionCompression h D).ker :=
  (zeroSurfaceKernelEquiv h hh D).finrank_eq


end PeriodicAcoustic.Remark154
