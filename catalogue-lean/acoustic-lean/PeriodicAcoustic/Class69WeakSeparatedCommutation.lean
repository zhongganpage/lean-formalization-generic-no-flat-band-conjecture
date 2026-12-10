import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! Commuting the separated terms on test vectors suffices for
invariance of a weak sum kernel. No iterate of the solution is assumed. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class69

theorem symmetric_sum_kernel_image_test
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A B : D →ₗ[ℂ] H)
    (hA : ∀ f g : D, inner ℂ (A f) g.val = inner ℂ f.val (A g))
    (hB : ∀ f g : D, inner ℂ (B f) g.val = inner ℂ f.val (B g))
    (f v : D) (hf : A f+B f = 0)
    (hvA : A v ∈ D) (hvB : B v ∈ D)
    (hc : A ⟨B v,hvB⟩ = B ⟨A v,hvA⟩) :
    inner ℂ (A v+B v) (A f) = 0 := by
  let x : D := ⟨A v,hvA⟩
  let y : D := ⟨B v,hvB⟩
  calc
    _ = inner ℂ (A (x+y)) f.val := (hA (x+y) f).symm
    _ = inner ℂ (A x+B x) f.val := by rw [map_add,show A y = B x from hc]
    _ = inner ℂ x.val (A f+B f) := by
      rw [inner_add_left,inner_add_right,hA,hB]
    _ = _ := by rw [hf,inner_zero_right]

/-- On an exact sum kernel the first symmetric term is also symmetric
with respect to the weight given by the sum of the two separated mass
multipliers, provided each weight commutes with the opposite term. -/
theorem weighted_symmetric_on_sum_kernel
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (A B : D →ₗ[ℂ] H)
    (U V : H →ₗ[ℂ] H) (U' V' : D →ₗ[ℂ] D)
    (hU' : ∀ z, (U' z).val = U z.val) (hV' : ∀ z, (V' z).val = V z.val)
    (hU : U.IsSymmetric) (hV : V.IsSymmetric)
    (hA : ∀ f g : D, inner ℂ (A f) g.val = inner ℂ f.val (A g))
    (hB : ∀ f g : D, inner ℂ (B f) g.val = inner ℂ f.val (B g))
    (hVA : ∀ f, V (A f) = A (V' f))
    (hUB : ∀ f, U (B f) = B (U' f))
    (f g : D) (hf : A f+B f = 0) (hg : A g+B g = 0) :
    inner ℂ ((U+V) (A f)) g.val = inner ℂ f.val ((U+V) (A g)) := by
  have hAf : A f = -B f := eq_neg_of_add_eq_zero_left hf
  have hAg : A g = -B g := eq_neg_of_add_eq_zero_left hg
  have hVS : inner ℂ (V (A f)) g.val = inner ℂ f.val (V (A g)) := by
    rw [hVA f,hA (V' f) g,hV' f,hV]
  have hUS : inner ℂ (U (B f)) g.val = inner ℂ f.val (U (B g)) := by
    rw [hUB f,hB (U' f) g,hU' f,hU]
  change inner ℂ (U (A f)+V (A f)) g.val = inner ℂ f.val (U (A g)+V (A g))
  rw [inner_add_left,inner_add_right,hVS,hAf,hAg]
  simp only [map_neg,inner_neg_left,inner_neg_right,hUS]

end PeriodicAcoustic.Class69

