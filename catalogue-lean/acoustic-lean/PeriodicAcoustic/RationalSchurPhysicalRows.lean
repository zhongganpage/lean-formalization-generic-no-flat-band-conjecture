import PeriodicAcoustic.RationalSchurMatrices
import PeriodicAcoustic.MassWeightedFiniteTrials

/-! Physical synthesis and exact residual rows of Gaussian-rational Schur trials. -/

noncomputable section

open MeasureTheory UnitAddTorus Matrix ContinuousLinearMap
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic

open ComplexResidual

attribute [local instance] circleHaarMeasureSpace

namespace RationalTrigTensor

def physicalPencil (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) :
    formGraph 0 →L[ℂ] formGraph 0 :=
  complexFormPencil A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
    (rationalPhysicalComplexPhase q)

namespace SchurTrial

variable {S F : Finset Index} (X : SchurTrial S F) (hFS : Disjoint F S)

def rawRight : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  rawExteriorTrialFromMatrix F S hFS (GaussianRat.complexMatrix X.right)

def rawLeftAdjoint : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  rawExteriorTrialFromMatrix F S hFS (GaussianRat.complexMatrix X.leftᴴ)

private theorem matrixTrial_supported (M : Matrix F S ℂ) (v : EuclideanSpace ℂ S) :
    FourierGraphSupported F (rawExteriorTrialFromMatrix F S hFS M v).1 := by
  intro n hn
  rw [rawExteriorTrialFromMatrix_coeff,dite_eq_right hn]

theorem rawRight_supported (v : EuclideanSpace ℂ S) :
    FourierGraphSupported F ((X.rawRight hFS) v).1 := matrixTrial_supported hFS _ v

theorem rawLeftAdjoint_supported (v : EuclideanSpace ℂ S) :
    FourierGraphSupported F ((X.rawLeftAdjoint hFS) v).1 := matrixTrial_supported hFS _ v

private theorem matrixTrial_coefficients (M : Matrix F S ℂ) (v : EuclideanSpace ℂ S) :
    finiteFourierCoefficients F (rawExteriorTrialFromMatrix F S hFS M v).1 = M *ᵥ v.ofLp := by
  funext n
  rw [finiteFourierCoefficients,rawExteriorTrialFromMatrix_coeff,dite_eq_left n.2]

theorem rawRight_coefficients (v : EuclideanSpace ℂ S) :
    finiteFourierCoefficients F ((X.rawRight hFS) v).1 = GaussianRat.complexMatrix X.right *ᵥ v.ofLp :=
  matrixTrial_coefficients hFS _ v

theorem rawLeftAdjoint_coefficients (v : EuclideanSpace ℂ S) :
    finiteFourierCoefficients F ((X.rawLeftAdjoint hFS) v).1 = GaussianRat.complexMatrix X.leftᴴ *ᵥ v.ofLp :=
  matrixTrial_coefficients hFS _ v

end SchurTrial

private theorem physicalLow_supported (S : Finset Index) (v : EuclideanSpace ℂ S) :
    FourierGraphSupported S (lowMassChart S v).1 :=
  (fourierGraphSupported_iff_mem_lowGraph S _).mpr (lowMassChart S v).2

private theorem physicalLow_coefficients (S : Finset Index) (v : EuclideanSpace ℂ S) :
    finiteFourierCoefficients S (lowMassChart S v).1 = v.ofLp := by
  funext n
  rw [finiteFourierCoefficients,lowMassChart_coeff,dite_eq_left n.2]

theorem rawTrialDifference_apply {S : Finset Index} (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S)
    (v : EuclideanSpace ℂ S) :
    rawTrialDifference S R v = (lowMassChart S v).1 - (R v).1 := by
  simp only [rawTrialDifference,lowMassPhysicalMap,_root_.sub_apply,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe]

theorem rawTrialDifference_supported {S F : Finset Index}
    (R : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (v : EuclideanSpace ℂ S)
    (hR : FourierGraphSupported F (R v).1) : FourierGraphSupported (S ∪ F) (rawTrialDifference S R v) := by
  rw [rawTrialDifference_apply]
  exact ((physicalLow_supported S v).mono Finset.subset_union_left).sub (hR.mono Finset.subset_union_right)

private theorem inner_sub_row {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (a b c : H) :
    inner ℂ a (b - c) = inner ℂ a b - inner ℂ a c := inner_sub_right _ _ _

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S)

set_option maxHeartbeats 1500000 in
/-- The actual weak rows of the right residual are the dimensionless
rational residual rows multiplied by the physical energy unit. -/
theorem physicalRightSchurRow (G : Finset Index) (v : EuclideanSpace ℂ S) (n : G) :
    inner ℂ (fourierGraphMode n.1) (A.physicalPencil q e (rawTrialDifference S (X.rawRight hFS) v)) =
      (fourierEnergyUnit : ℂ) * (GaussianRat.complexMatrix (A.rightSchurResidual q e X G) *ᵥ v.ofLp) n := by
  rw [rawTrialDifference_apply,map_sub,
    @inner_sub_row (formGraph 0) _ (Submodule.innerProductSpace (formGraph 0))]
  have hLow := A.inner_complexFormPencil_mulVec q e G S (lowMassChart S v).1 (physicalLow_supported S v) n
  have hRight := A.inner_complexFormPencil_mulVec q e G F ((X.rawRight hFS) v).1 (X.rawRight_supported hFS v) n
  change inner ℂ (fourierGraphMode n.1) (A.physicalPencil q e (lowMassChart S v).1) = _ at hLow
  change inner ℂ (fourierGraphMode n.1) (A.physicalPencil q e ((X.rawRight hFS) v).1) = _ at hRight
  rw [hLow,hRight,physicalLow_coefficients,X.rawRight_coefficients hFS,A.rightSchurResidual_mulVec]
  simp only [Pi.sub_apply,mul_sub]

set_option maxHeartbeats 1500000 in
/-- The adjoint left weak rows are obtained using the same physical
energy scale and the conjugate transpose of the rational left residual. -/
theorem physicalLeftAdjointSchurRow (G : Finset Index) (v : EuclideanSpace ℂ S) (n : G) :
    inner ℂ (fourierGraphMode n.1) ((A.physicalPencil q e).adjoint (rawTrialDifference S (X.rawLeftAdjoint hFS) v)) =
      (fourierEnergyUnit : ℂ) * (GaussianRat.complexMatrix (A.leftSchurResidual q e X G)ᴴ *ᵥ v.ofLp) n := by
  rw [rawTrialDifference_apply,map_sub,
    @inner_sub_row (formGraph 0) _ (Submodule.innerProductSpace (formGraph 0))]
  have hLow := A.inner_complexFormPencil_adjoint_mulVec q e G S (lowMassChart S v).1 (physicalLow_supported S v) n
  have hLeft := A.inner_complexFormPencil_adjoint_mulVec q e G F ((X.rawLeftAdjoint hFS) v).1
    (X.rawLeftAdjoint_supported hFS v) n
  change inner ℂ (fourierGraphMode n.1) ((A.physicalPencil q e).adjoint (lowMassChart S v).1) = _ at hLow
  change inner ℂ (fourierGraphMode n.1) ((A.physicalPencil q e).adjoint ((X.rawLeftAdjoint hFS) v).1) = _ at hLeft
  rw [hLow,hLeft,physicalLow_coefficients,X.rawLeftAdjoint_coefficients hFS,A.leftSchurResidual_adjoint_mulVec]
  simp only [Pi.sub_apply,mul_sub]

end RationalTrigTensor

end PeriodicAcoustic
