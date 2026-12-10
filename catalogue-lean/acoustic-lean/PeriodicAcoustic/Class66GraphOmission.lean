import PeriodicAcoustic.ComplexPencilInvertibility

/-! A congruence from an injective matched graph pencil certifies a
physical complex inverse and an omitted real phase. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class66

private theorem injective_adjoint_congruence {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [CompleteSpace U]
    (J P : U →L[ℂ] U) (hJ : Function.Bijective J) (hP : Function.Injective P) :
    Function.Injective (J.adjoint.comp (P.comp J)) := by
  have hAdj : Function.Injective J.adjoint := by
    intro u v huv
    apply ext_inner_left ℂ
    intro x
    obtain ⟨w,rfl⟩ := hJ.surjective x
    rw [← J.adjoint_inner_right, ← J.adjoint_inner_right, huv]
  exact hAdj.comp (hP.comp hJ.injective)

theorem complexFormPencil_injective_of_graph_congruence
    (A : Field) (hA : BoundedField A) (E : ℝ) (z : Fin 3 → ℂ)
    (J P : formGraph 0 →L[ℂ] formGraph 0) (hJ : Function.Bijective J)
    (hP : Function.Injective P)
    (hEq : J.adjoint.comp (P.comp J) = complexFormPencil A hA E z) :
    Function.Injective (complexFormPencil A hA E z) := by
  rw [← hEq]
  exact injective_adjoint_congruence J P hJ hP

/-- In the physical elliptic graph, injectivity from a bijective weak
congruence gives bounded invertibility at the original complex phase. -/
theorem isUnit_complexFormPencil_of_graph_congruence
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (z : Fin 3 → ℂ) (J P : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : Function.Bijective J) (hP : Function.Injective P)
    (hEq : J.adjoint.comp (P.comp J) = complexFormPencil A hA E z) :
    IsUnit (complexFormPencil A hA E z) := by
  apply (isUnit_complexFormPencil_iff_omitted A hA ha hell E z).mpr
  rintro ⟨u,hu,hKernel⟩
  exact hu (complexFormPencil_injective_of_graph_congruence A hA E z J P hJ hP hEq
    (hKernel.trans (map_zero _).symm))

theorem exists_real_omission_of_complexFormPencil_isUnit
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (z : Fin 3 → ℂ) (h : IsUnit (complexFormPencil A hA E z)) :
    ∃ k : Phase, ¬ Present A k E :=
  not_forall.mp (not_flat_of_complex_injective A hA a ha hell E z
    (ContinuousLinearMap.isUnit_iff_bijective.mp h).injective)

/-- A single injective graph congruence suffices for physical
omission of the energy at some real phase. -/
theorem exists_real_omission_of_graph_congruence
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (E : ℝ) (z : Fin 3 → ℂ) (J P : formGraph 0 →L[ℂ] formGraph 0)
    (hJ : Function.Bijective J) (hP : Function.Injective P)
    (hEq : J.adjoint.comp (P.comp J) = complexFormPencil A hA E z) :
    ∃ k : Phase, ¬ Present A k E :=
  not_forall.mp (not_flat_of_complex_injective A hA a ha hell E z
    (complexFormPencil_injective_of_graph_congruence A hA E z J P hJ hP hEq))

end PeriodicAcoustic.Class66
