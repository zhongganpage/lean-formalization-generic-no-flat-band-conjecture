import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The finite-index Hermitian pencil argument after the reflection
reduction to two boundary operators. The interpolation step uses an
algebraic left inverse of the injective off-diagonal operator. -/

noncomputable section

open Set
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- A nonzero kernel at a parameter of the boundary pencil. -/
def BoundaryPencilPresent (A B : H →ₗ[ℂ] H) (z : ℂ) : Prop :=
  ∃ u : H, u ≠ 0 ∧ A u + z • B u = 0

private theorem boundaryPencil_cross_pairing {A B : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) {z w : ℂ} (hzw : w ≠ conj z) {x y : H}
    (hx : A x + z • B x = 0) (hy : A y + w • B y = 0) :
    inner ℂ x (A y) = 0 := by
  have hxe : A x = (-z) • B x := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hx
  have hye : A y = (-w) • B y := by
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hy
  have h := hA x y
  rw [hxe, hye, inner_smul_left, inner_smul_right, hB x y] at h
  have hn : conj (-z) - -w ≠ 0 := by
    simp only [map_neg, sub_neg_eq_add]
    exact fun hzero => hzw (by linear_combination hzero)
  have hp : (conj (-z) - -w) * inner ℂ x (B y) = 0 := by
    rw [sub_mul, h, sub_self]
  rw [hye, inner_smul_right, (mul_eq_zero.mp hp).resolve_left hn, mul_zero]

/-- On a region disjoint from its conjugate, a Hermitian pencil with
injective second term has at most `finrank ℂ V` exceptional parameters.
The finite-dimensional comparison `P` records all directions where
the first form can fail to be strictly positive. -/
theorem boundaryPencil_finite_on_conjugate_disjoint (A B : H →ₗ[ℂ] H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBi : Function.Injective B)
    (P : H →ₗ[ℂ] V) (hP : ∀ x ≠ 0, P x = 0 → 0 < (inner ℂ x (A x)).re)
    (U : Set ℂ) (hU : ∀ z ∈ U, ∀ w ∈ U, w ≠ conj z) :
    ∃ h : {z ∈ U | BoundaryPencilPresent A B z}.Finite,
      h.toFinset.card ≤ Module.finrank ℂ V := by
  classical
  let S : Set ℂ := {z ∈ U | BoundaryPencilPresent A B z}
  choose u hne heq using (fun z : S => z.2.2)
  obtain ⟨C, hC⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hBi)
  have hCB (x : H) : C (B x) = x := DFunLike.congr_fun hC x
  let T : Module.End ℂ H := -(C.comp A)
  have hEV (z : S) : T.HasEigenvector (z : ℂ) (u z) := by
    refine ⟨(Module.End.mem_eigenspace_iff).mpr ?_, hne z⟩
    have he : A (u z) = -(z : ℂ) • B (u z) := by
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact heq z
    simp [T, he, hCB]
  have hu := T.eigenvectors_linearIndependent' (fun z : S => (z : ℂ))
    Subtype.coe_injective u hEV
  let W := Submodule.span ℂ (range u)
  have hW (x : H) (hx : x ∈ W) : ∀ y ∈ W, inner ℂ x (A y) = 0 := by
    refine Submodule.span_induction (p := fun x _ => ∀ y ∈ W, inner ℂ x (A y) = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i,rfl⟩ y hy
      refine Submodule.span_induction (p := fun y _ => inner ℂ (u i) (A y) = 0)
        ?_ (by simp) ?_ ?_ hy
      · rintro _ ⟨j,rfl⟩
        exact boundaryPencil_cross_pairing hA hB (hU i i.2.1 j j.2.1) (heq i) (heq j)
      · intro y₀ y₁ _ _ h₀ h₁
        rw [map_add, inner_add_right, h₀, h₁, add_zero]
      · intro c y _ he
        rw [map_smul, inner_smul_right, he, mul_zero]
    · simp
    · intro x₀ x₁ _ _ h₀ h₁ y hy
      rw [inner_add_left, h₀ y hy, h₁ y hy, add_zero]
    · intro c x _ he y hy
      rw [inner_smul_left, he y hy, mul_zero]
  have hPinj : InjOn P W := by
    intro x hx y hy he
    by_contra hxy
    have hxyW : x-y ∈ W := W.sub_mem hx hy
    have hp := hP (x-y) (sub_ne_zero.mpr hxy) (by simp [he])
    rw [hW _ hxyW _ hxyW, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)
  have hPu := hu.map_injOn P hPinj
  have : Finite S := hPu.finite
  let hS : S.Finite := Set.toFinite S
  let _ : Fintype S := hS.fintype
  exact ⟨hS, by simpa [Set.Finite.card_toFinset] using hPu.fintype_card_le_finrank⟩

/-- A Hermitian boundary pencil meeting the finite-index comparison
omits some parameter in each infinite subset of the upper half-plane. -/
theorem boundaryPencil_omitted_in_upper (A B : H →ₗ[ℂ] H)
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (hBi : Function.Injective B)
    (P : H →ₗ[ℂ] V) (hP : ∀ x ≠ 0, P x = 0 → 0 < (inner ℂ x (A x)).re)
    (U : Set ℂ) (hInf : U.Infinite) (hU : ∀ z ∈ U, 0 < z.im) :
    ∃ z ∈ U, ¬ BoundaryPencilPresent A B z := by
  have hsep : ∀ z ∈ U, ∀ w ∈ U, w ≠ conj z := by
    intro z hz w hw he
    have hzi := hU z hz
    have hwi := hU w hw
    rw [he, Complex.conj_im] at hwi
    linarith
  obtain ⟨hF,_⟩ := boundaryPencil_finite_on_conjugate_disjoint A B hA hB hBi P hP U hsep
  by_contra! h
  exact hInf (hF.subset fun z hz => ⟨hz,h z hz⟩)

end PeriodicAcoustic
