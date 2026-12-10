import PeriodicAcoustic.Class69PhysicalRowPairing
import PeriodicAcoustic.Class69WeightedModalValues
import PeriodicAcoustic.Class69WeakFluxSystem
import PeriodicAcoustic.Class37AxialBandDensity

/-! The actual full weighted weak kernel projects to every scalar
channel in the common transverse eigenbasis. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Scalar axial value of a physical state in one weighted mode. -/
def modalGraphValue (τ : TransverseL2) : formGraph 0 →L[ℂ] AxialCircleL2 :=
  (modalAxialExtract τ).comp (formGraphValue 0)

def modalGraphMomentum (τ : TransverseL2) : formGraph 0 →L[ℂ] AxialCircleL2 :=
  (modalAxialExtract τ).comp (formGraphGrad 0 0)

def modalGraphFlux (a : C(UnitAddCircle,ℝ)) (τ : TransverseL2) (z : ℂ) :
    formGraph 0 →L[ℂ] AxialCircleL2 :=
  (axialCircleProfileMultiplier a).comp (modalGraphMomentum τ+z • modalGraphValue τ)

private theorem modalGraphValue_on_project (τ : TransverseL2) (m : ℤ) (u : formGraph 0) :
    modalGraphValue τ (axialProjection m u) =
      modalAxialCoeff τ (formGraphValue 0 u) m • fourierBasis m := by
  rw [modalGraphValue,ContinuousLinearMap.comp_apply,axialProjection_value,modalAxialExtract_projected]

private theorem modalGraphFlux_on_project (a : C(UnitAddCircle,ℝ)) (τ : TransverseL2) (z : ℂ)
    (m : ℤ) (u : formGraph 0) :
    modalGraphFlux a τ z (axialProjection m u) =
      axialCircleProfileMultiplier a
        ((shiftMomentum z m*modalAxialCoeff τ (formGraphValue 0 u) m) • fourierBasis m) := by
  unfold modalGraphFlux modalGraphMomentum
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,axialProjection_first_grad,
    Pi.zero_apply,add_zero,map_smul]
  change axialCircleProfileMultiplier a
    ((((2*Real.pi*(m:ℝ):ℝ):ℂ) • modalGraphValue τ (axialProjection m u))+
      z • modalGraphValue τ (axialProjection m u)) = _
  rw [modalGraphValue_on_project,smul_smul,smul_smul,← add_smul]
  simp only [shiftMomentum,add_mul,map_smul]

private def axialCircleCoeffCLM (r : ℤ) : AxialCircleL2 →L[ℂ] ℂ :=
  innerSL ℂ (fourierBasis r)

private theorem axialCircleCoeffCLM_apply (r : ℤ) (f : AxialCircleL2) :
    axialCircleCoeffCLM r f = fourierCoeff f r := by
  change inner ℂ (fourierBasis r) f = _
  rw [← HilbertBasis.repr_apply_apply,fourierBasis_repr]

private theorem graphCLM_apply_eq_of_axialRows
    (L R : formGraph 0 →L[ℂ] ℂ) (u : formGraph 0)
    (h : ∀ m : ℤ, L (axialProjection m u) = R (axialProjection m u)) : L u = R u := by
  have hK (K : ℕ) : L (axialBandGraphProjection K u) = R (axialBandGraphProjection K u) := by
    simp only [axialBandGraphProjection,sum_apply,map_sum,h]
  have hL := L.continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u)
  have hR := R.continuous.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u)
  exact tendsto_nhds_unique hL (hR.congr fun K => (hK K).symm)

namespace SeparatedFieldData

variable {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)

private theorem projected_modal_test (β : TransversePhase) (z : ℂ) (E : ℝ)
    (ψ : TransverseFormVector β) (eig : ι → ℝ) (heig : d.IsCommonWeakEigenmode β E ψ eig)
    (r m : ℤ) (v u : formGraph 0)
    (hv : axialProjection r v = v) (hψ : transverseGraphSector β r v = ψ) :
    let τ := weightedTransverseTest d.transverseMass ψ.val
    inner ℂ v (d.pencil β z E (axialProjection m u)) =
      shiftMomentum z r*fourierCoeff (modalGraphFlux d.axialConductivity τ z (axialProjection m u)) r+
        fourierCoeff (d.modalPotentialOperator E eig (modalGraphValue τ (axialProjection m u))) r := by
  let τ := weightedTransverseTest d.transverseMass ψ.val
  let uM := transverseGraphSector β m u
  let w := transverseWeightedPair d.transverseMass ψ.val uM.val
  have h0 : modalAxialCoeff τ (formGraphValue 0 u) m = w := by
    rw [modalAxialCoeff_eq,inner_weightedTransverseTest]
    rfl
  have hL := d.projected_row_pair β z E r m v u
  dsimp only at hL
  rw [hv,hψ] at hL
  have hS : (∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*
      (transverseWeakForm (fun y i j => d.transverseTensor q i j y) ψ (transverseGraphSector β m u)-
        (E:ℂ)*transverseWeightedPair (d.transverseDensity q) ψ.val (transverseGraphSector β m u).val)) =
      ∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*((eig q:ℂ)*w) := by
    apply Finset.sum_congr rfl
    intro q _
    exact congrArg (fun b : ℂ => fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*b)
      (heig q (transverseGraphSector β m u))
  rw [hS] at hL
  change inner ℂ v (d.pencil β z E (axialProjection m u)) = _
  rw [hL,modalGraphFlux_on_project,modalGraphValue_on_project,h0,axialCircleProfileMultiplier_mode_coeff,
    d.modalPotentialOperator_mode_coeff]
  rw [show (∑ q, fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*((eig q:ℂ)*w)) =
      ∑ q, (eig q:ℂ)*fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*w by
        exact Finset.sum_congr rfl (fun _ _ => by ring)]
  change shiftMomentum z r*shiftMomentum z m*fourierCoeff _ _*w+_-(E:ℂ)*fourierCoeff _ _*w = _
  ring

/-- The actual weighted weak equation tested against one common mode is
the scalar weak Fourier equation, with no support assumption. -/
theorem modal_test (β : TransversePhase) (z : ℂ) (E : ℝ)
    (ψ : TransverseFormVector β) (eig : ι → ℝ) (heig : d.IsCommonWeakEigenmode β E ψ eig)
    (r : ℤ) (u : formGraph 0) :
    let τ := weightedTransverseTest d.transverseMass ψ.val
    ∃ v : formGraph 0,
      inner ℂ v (d.pencil β z E u) =
        shiftMomentum z r*fourierCoeff (modalGraphFlux d.axialConductivity τ z u) r+
          fourierCoeff (d.modalPotentialOperator E eig (modalGraphValue τ u)) r := by
  let τ := weightedTransverseTest d.transverseMass ψ.val
  obtain ⟨v,hv,hψ⟩ := exists_transverseGraphSector_test β r ψ
  refine ⟨v,?_⟩
  let L := (innerSL ℂ v).comp (d.pencil β z E)
  let R := shiftMomentum z r • (axialCircleCoeffCLM r).comp (modalGraphFlux d.axialConductivity τ z)+
    (axialCircleCoeffCLM r).comp ((d.modalPotentialOperator E eig).comp (modalGraphValue τ))
  have h := graphCLM_apply_eq_of_axialRows L R u (fun m => by
    have hp := d.projected_modal_test β z E ψ eig heig r m v u hv hψ
    simpa only [L,R,ContinuousLinearMap.comp_apply,innerSL_apply_apply,add_apply,smul_apply,smul_eq_mul,
      axialCircleCoeffCLM_apply] using hp)
  simpa only [L,R,ContinuousLinearMap.comp_apply,innerSL_apply_apply,add_apply,smul_apply,smul_eq_mul,
    axialCircleCoeffCLM_apply] using h

/-- Every common transverse mode of an actual physical kernel vector
satisfies the scalar weak axial value/flux equations. -/
theorem modalWeakFlux_of_kernel (β : TransversePhase) (z : ℂ) (E : ℝ)
    (ψ : TransverseFormVector β) (eig : ι → ℝ) (heig : d.IsCommonWeakEigenmode β E ψ eig)
    (u : formGraph 0) (hu : d.pencil β z E u = 0) :
    ∃ w : WeakScalarFlux d.axialConductivity (d.modalAxialPotential E eig) z,
      w.value = modalGraphValue (weightedTransverseTest d.transverseMass ψ.val) u := by
  let τ := weightedTransverseTest d.transverseMass ψ.val
  let F := modalGraphValue τ u
  let G := modalGraphMomentum τ u
  let P := modalGraphFlux d.axialConductivity τ z u
  let Q := d.modalPotentialOperator E eig F
  let H := -z • P-Q
  have hp : P = axialCircleProfileMultiplier d.axialConductivity (G+z • F) := rfl
  refine ⟨⟨F,P,G,H,?_,?_,?_,?_⟩,rfl⟩
  · intro r
    exact modalAxialExtract_axial_momentum_coeff τ u r
  · intro r
    obtain ⟨v,hv⟩ := d.modal_test β z E ψ eig heig r u
    rw [hu,inner_zero_right] at hv
    change 0 = shiftMomentum z r*fourierCoeff P r+fourierCoeff Q r at hv
    change fourierCoeff H r = _
    rw [← axialCircleCoeffCLM_apply r H]
    change axialCircleCoeffCLM r (-z • P-Q) = _
    simp only [map_sub,map_smul,smul_eq_mul,axialCircleCoeffCLM_apply]
    unfold shiftMomentum at hv
    linear_combination hv
  · rw [hp]
    filter_upwards [axialCircleProfileMultiplier_ae d.axialConductivity (G+z • F),
      Lp.coeFn_add G (z • F),Lp.coeFn_smul z F] with t hx hsum hs
    rw [hx,hsum,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul]
  · have hQ := d.modalPotentialOperator_ae E eig F
    filter_upwards [Lp.coeFn_sub (-z • P) Q,Lp.coeFn_smul (-z) P,hQ] with t hsub hsm hQ
    rw [show H t = _ from hsub,Pi.sub_apply,hsm,Pi.smul_apply,smul_eq_mul,hQ]
    ring

end SeparatedFieldData

end PeriodicAcoustic.Class69
