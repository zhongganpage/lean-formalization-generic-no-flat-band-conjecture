import PeriodicAcoustic.Class43FiniteNeumannPaths
import PeriodicAcoustic.Class43NeumannBound

/-! The finite path operator and the norm-certified Neumann approximation
act identically on the retained Fourier graph. -/

noncomputable section

open UnitAddTorus ContinuousLinearMap

namespace PeriodicAcoustic.Class43

attribute [local instance] circleHaarMeasureSpace

set_option backward.isDefEq.respectTransparency false

private theorem finiteNeumannInverse_apply_eq_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (Γ : ℝ) (m : ℕ) (u : H) :
    finiteNeumannInverse T Γ m u =
      ((Γ⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.range (m+1), ((1-((Γ⁻¹ : ℝ) : ℂ) • T)^j) u := by
  simp only [finiteNeumannInverse,mul_apply_eq_comp,smul_apply,one_apply_eq_self,
    RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,sum_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- The graph Schur approximation with a finite Neumann inverse is exactly
the finite path approximation at a real phase. The equality holds for
every retained graph vector. -/
theorem graphSchurWithInverse_finiteNeumann_eq_neumannSchurApply
    (A : TrigTensor) (E : ℝ) (k : Phase) (S : Finset Index) (Γ : ℝ) (m : ℕ)
    (v : lowGraph 0 S) :
    graphSchurWithInverse S (formPencil A.field A.boundedField E k)
      (@finiteNeumannInverse (exteriorGraph 0 S) _ (Submodule.innerProductSpace _)
        (graphExterior S (formPencil A.field A.boundedField E k)) Γ m) v =
      neumannSchurApply A E (fun i => (k i : ℂ)) S ((Γ⁻¹ : ℝ) : ℂ) m v := by
  let T := formPencil A.field A.boundedField E k
  let z : Fin 3 → ℂ := fun i => (k i : ℂ)
  have hT : T = complexFormPencil A.field A.boundedField E z :=
    formPencil_eq_complexFormPencil A.field A.boundedField E k
  have hR : (1 : exteriorGraph 0 S →L[ℂ] exteriorGraph 0 S) -
      ((Γ⁻¹ : ℝ) : ℂ) • graphExterior S T = exteriorRelaxation A E z S ((Γ⁻¹ : ℝ) : ℂ) := by
    unfold graphExterior exteriorRelaxation complexExteriorCompression
    rw [hT]
  let D := @finiteNeumannInverse (exteriorGraph 0 S) _ (Submodule.innerProductSpace _)
    (graphExterior S T) Γ m
  have hI (u : exteriorGraph 0 S) : D u =
      ((Γ⁻¹ : ℝ) : ℂ) • ∑ j ∈ Finset.range (m+1),
        ((exteriorRelaxation A E z S ((Γ⁻¹ : ℝ) : ℂ))^j) u := by
    unfold D
    rw [finiteNeumannInverse_apply_eq_sum,hR]
  change graphSchurWithInverse S T D v =
    neumannSchurApply A E z S ((Γ⁻¹ : ℝ) : ℂ) m v
  unfold graphSchurWithInverse neumannSchurApply
  simp only [sub_apply,comp_apply,hI]
  unfold ComplexResidual.lowBlock ComplexResidual.upperBlock ComplexResidual.lowerBlock
  rw [← hT]
  rfl

end PeriodicAcoustic.Class43
