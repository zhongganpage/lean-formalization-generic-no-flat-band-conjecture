import PeriodicAcoustic.Class38HalfWeakInverse
import PeriodicAcoustic.ComplexExteriorBounds
import PeriodicAcoustic.FibreResolvent

/-! The conjugate phase is the adjoint of the actual weak form, and
each half-resolvent value map is compact in physical L². -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

attribute [local instance] circleHaarMeasureSpace

private theorem fieldEntry_hermitian_pair (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (i j : Fin 3) (f g : CellL2) :
    conj (inner ℂ f (fieldEntryCLM A hA i j g)) = inner ℂ g (fieldEntryCLM A hA j i f) := by
  rw [L2.inner_def,L2.inner_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae A hA i j g,fieldEntryCLM_ae A hA j i f] with x hp hq
  simp only [hp,hq,RCLike.inner_apply,map_mul,Complex.conj_conj,Complex.conj_ofReal,hs x i j]
  ring

/-- The physical complex weak pencil is adjoint to the pencil at the
conjugate phase for real symmetric coefficients. -/
theorem complexFormPencil_conjugate_pairing (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (E : ℝ) (z : Fin 3 → ℂ) (v u : formGraph 0) :
    inner ℂ v (complexFormPencil A hA E z u) =
      star (inner ℂ u (complexFormPencil A hA E (fun i => conj (z i)) v)) := by
  symm
  change conj (inner ℂ u (complexFormPencil A hA E (fun i => conj (z i)) v)) = _
  rw [inner_complexFormPencil,inner_complexFormPencil,map_sub,map_mul,Complex.conj_ofReal,inner_conj_symm]
  congr 1
  simp only [map_sum,Complex.conj_conj,fieldEntry_hermitian_pair A hA hs]
  exact Finset.sum_comm

/-- Actual weak inverses for conjugate phases are adjoint after taking
their physical values. -/
theorem axialHalfWeakInverse_conjugate_phase_value_pairing
    (σ : ℤ) (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (E : ℝ) (z : Fin 3 → ℂ)
    (S R : CellL2 →L[ℂ] axialHalfGraph σ)
    (hS : ∀ (f : CellL2) (v : axialHalfGraph σ),
      inner ℂ v.1 (complexFormPencil A hA E z (S f).1) = inner ℂ (axialHalfValue σ v) f)
    (hR : ∀ (f : CellL2) (v : axialHalfGraph σ),
      inner ℂ v.1 (complexFormPencil A hA E (fun i => conj (z i)) (R f).1) =
        inner ℂ (axialHalfValue σ v) f)
    (g f : CellL2) :
    inner ℂ g (axialHalfValue σ (S f)) = inner ℂ (axialHalfValue σ (R g)) f :=
  axialHalfWeakInverse_value_adjoint_pairing σ _ _ (complexFormPencil_conjugate_pairing A hA hs E z)
    S R hS hR g f

/-- The values of a bounded half-graph solution map have compact
physical image on bounded sets. -/
theorem isCompactOperator_axialHalfWeakInverse_value
    (σ : ℤ) (S : CellL2 →L[ℂ] axialHalfGraph σ) :
    IsCompactOperator ((axialHalfValue σ).comp S) :=
  (isCompactOperator_formGraphValue.comp_clm (axialHalfGraph σ).subtypeL).comp_clm S

end PeriodicAcoustic.Class38
