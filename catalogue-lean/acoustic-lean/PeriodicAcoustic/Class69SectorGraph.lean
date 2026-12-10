import PeriodicAcoustic.Class69SeparatedRowPairing
import PeriodicAcoustic.Class38ConstantRowShellTail

/-! The transverse graph carried by one physical axial Fourier row. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem sectorForcing_coeff_pad (r : ℤ) (f : CellL2) (m : TransverseFrequency) :
    mFourierCoeff (transverseSectorForcing r f) m = mFourierCoeff f (Fin.cases r m) := by
  simpa only [Fin.cases_succ] using transverseSectorForcing_coeff r f (Fin.cases r m) rfl

private theorem physicalGradient_coeff (u : formGraph 0) (n : Index) (j : Fin 3) :
    mFourierCoeff (formGraphGrad 0 j u) n =
      (momentum 0 n j:ℂ)*mFourierCoeff (formGraphValue 0 u) n :=
  (mem_formGraph 0 _).mp u.property j n

/-- Extract the actual transverse Sobolev vector at a fixed axial label. -/
def transverseGraphSector (β : TransversePhase) (r : ℤ) (u : formGraph 0) : TransverseFormVector β where
  val := transverseSectorForcing r (formGraphValue 0 u)
  grad j := transverseSectorForcing r (formGraphGrad 0 j.succ u+(β j:ℂ) • formGraphValue 0 u)
  grad_coeff j m := by
    rw [sectorForcing_coeff_pad,sectorForcing_coeff_pad]
    rw [← coefficientCLM_apply (Fin.cases r m) (formGraphGrad 0 j.succ u+
      (β j:ℂ) • formGraphValue 0 u),map_add,map_smul]
    simp only [coefficientCLM_apply,smul_eq_mul,physicalGradient_coeff,momentum,Pi.zero_apply,
      add_zero,Fin.cases_succ,transverseMomentum,Complex.ofReal_add,add_mul]

private theorem transverseFormVector_eq_of_value {β : TransversePhase}
    {u v : TransverseFormVector β} (h : u.val = v.val) : u = v := by
  have hg : u.grad = v.grad := by
    funext j
    apply (mFourierBasis (d := Fin 2)).repr.injective
    apply lp.ext
    funext m
    rw [mFourierBasis_repr,mFourierBasis_repr,u.grad_coeff,v.grad_coeff,h]
  cases u
  cases v
  congr

theorem transverseGraphSector_projection (β : TransversePhase) (r : ℤ) (u : formGraph 0) :
    transverseGraphSector β r (axialProjection r u) = transverseGraphSector β r u := by
  apply transverseFormVector_eq_of_value
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  simp only [transverseGraphSector,mFourierBasis_repr,sectorForcing_coeff_pad,axialProjection_value_coeff,
    Fin.cases_zero,ite_true]

/-- Every transverse weak test is represented in every physical row. -/
theorem exists_transverseGraphSector_test (β : TransversePhase) (r : ℤ)
    (v : TransverseFormVector β) :
    ∃ u : formGraph 0, axialProjection r u = u ∧ transverseGraphSector β r u = v := by
  have hPhase : shiftedTransversePhase β 0 r = β := by
    funext j
    simp [shiftedTransversePhase]
  let v' : TransverseFormVector (shiftedTransversePhase β 0 r) := hPhase.symm ▸ v
  let u := (fibreChart (linkedPhase β 0 0)).symm (transverseSectorLift β 0 r v')
  have hu : fibreChart (linkedPhase β 0 0) u = transverseSectorLift β 0 r v' :=
    (fibreChart (linkedPhase β 0 0)).apply_symm_apply _
  refine ⟨u,?_,?_⟩
  · apply (fibreChart (linkedPhase β 0 0)).injective
    rw [chart_axialProjection,hu,axialFormProjection_transverseSectorLift]
  · apply transverseFormVector_eq_of_value
    change transverseSectorForcing r (formGraphValue 0 u) = v.val
    rw [← transverseSectorRestriction_value β 0 r u,hu]
    unfold transverseSectorRestriction
    rw [shiftedAxialGauge_transverseSectorLift]
    change transverseL2Restriction (transverseL2Lift v'.val) = v.val
    rw [transverseL2Restriction_lift]
    have hVal {a b : TransversePhase} (h : a = b) (w : TransverseFormVector a) :
        ((h ▸ w : TransverseFormVector b)).val = w.val := by
      subst b
      rfl
    exact hVal hPhase.symm v

theorem axialL2Projection_supported (r : ℤ) (f : CellL2) :
    AxialL2SupportedOn ({r}:Set ℤ) (axialL2Projection r f) := by
  intro n hn
  rw [axialL2Projection_coeff,ite_eq_right (show n 0 ≠ r from hn)]

theorem shiftedGraphGrad_of_projected_supported (r : ℤ) (z : ℂ) (u : formGraph 0) (i : Fin 3) :
    AxialL2SupportedOn ({r}:Set ℤ)
      (formGraphGrad 0 i (axialProjection r u)+z • formGraphValue 0 (axialProjection r u)) := by
  rw [axialProjection_grad,axialProjection_value,← map_smul,← map_add]
  exact axialL2Projection_supported r _

theorem transverseGraphSector_grad_on_project (β : TransversePhase) (r : ℤ) (u : formGraph 0) (i : Fin 2) :
    transverseSectorForcing r (formGraphGrad 0 i.succ (axialProjection r u)+
      (β i:ℂ) • formGraphValue 0 (axialProjection r u)) = (transverseGraphSector β r u).grad i := by
  exact congrArg (fun v : TransverseFormVector β => v.grad i) (transverseGraphSector_projection β r u)

end PeriodicAcoustic.Class69
