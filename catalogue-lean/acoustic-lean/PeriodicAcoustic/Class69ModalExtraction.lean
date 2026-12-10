import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.Class38PaddedShellProjection
import PeriodicAcoustic.AxialProductInvariance

/-! A transverse mode extracts a scalar axial value and weak momentum
from an arbitrary physical Sobolev graph vector. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

abbrev AxialCircleL2 := Lp ℂ 2 (volume : Measure UnitAddCircle)

private def sectorValue (r : ℤ) : CellL2 →L[ℂ] TransverseL2 :=
  transverseL2Lift.toContinuousLinearMap.adjoint.comp (axialTraceToZero r)

private theorem sectorValue_eq (r : ℤ) (f : CellL2) :
    sectorValue r f = transverseSectorForcing r f := by
  rw [sectorValue,ContinuousLinearMap.comp_apply,axialTraceToZero_eq_transverseSectorForcing]
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact transverseL2Lift.inner_map_map _ _

private theorem sectorValue_project (r : ℤ) (f : CellL2) :
    sectorValue r (axialL2Projection r f) = sectorValue r f := by
  simp only [sectorValue,ContinuousLinearMap.comp_apply,axialTraceToZero_of_same_row]

/-- Coefficients of projection onto a transverse test mode, with its
mass factor already included in the chosen testing vector. -/
def modalAxialCoeff (ψ : TransverseL2) (f : CellL2) (r : ℤ) : ℂ :=
  inner ℂ ψ (sectorValue r f)

theorem modalAxialCoeff_eq (ψ : TransverseL2) (f : CellL2) (r : ℤ) :
    modalAxialCoeff ψ f r = inner ℂ ψ (transverseSectorForcing r f) := by
  rw [modalAxialCoeff,sectorValue_eq]

private theorem modalAxialCoeff_norm_le (ψ : TransverseL2) (f : CellL2) (r : ℤ) :
    ‖modalAxialCoeff ψ f r‖ ≤ ‖ψ‖*‖axialL2Projection r f‖ := by
  rw [modalAxialCoeff_eq,← norm_transverseSectorForcing]
  exact norm_inner_le_norm _ _

private theorem modalAxialCoeff_sq_summable (ψ : TransverseL2) (f : CellL2) :
    Summable (fun r : ℤ => ‖modalAxialCoeff ψ f r‖^2) := by
  apply ((axialL2Projection_norm_hasSum f).summable.mul_left (‖ψ‖^2)).of_nonneg_of_le
  · intro r
    exact sq_nonneg _
  · intro r
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (modalAxialCoeff_norm_le ψ f r) 2

private def modalAxialL2Value (ψ : TransverseL2) (f : CellL2) : AxialCircleL2 :=
  fourierBasis.repr.symm ⟨modalAxialCoeff ψ f,memℓp_gen (by simpa using modalAxialCoeff_sq_summable ψ f)⟩

private theorem modalAxialL2Value_coeff (ψ : TransverseL2) (f : CellL2) (r : ℤ) :
    fourierCoeff (modalAxialL2Value ψ f) r = modalAxialCoeff ψ f r := by
  rw [← fourierBasis_repr,modalAxialL2Value,LinearIsometryEquiv.apply_symm_apply]

private def modalAxialLinearMap (ψ : TransverseL2) : CellL2 →ₗ[ℂ] AxialCircleL2 where
  toFun := modalAxialL2Value ψ
  map_add' f g := by
    apply fourierBasis.repr.injective
    apply lp.ext
    funext r
    simp only [map_add,lp.coeFn_add,Pi.add_apply,fourierBasis_repr,modalAxialL2Value_coeff,
      modalAxialCoeff,inner_add_right]
  map_smul' c f := by
    apply fourierBasis.repr.injective
    apply lp.ext
    funext r
    simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,fourierBasis_repr,modalAxialL2Value_coeff,
      modalAxialCoeff,inner_smul_right,smul_eq_mul,RingHom.id_apply]

/-- Bounded modal projection onto the axial circle, with no finite
support assumption on the physical value. -/
def modalAxialExtract (ψ : TransverseL2) : CellL2 →L[ℂ] AxialCircleL2 :=
  (modalAxialLinearMap ψ).mkContinuous ‖ψ‖ (by
    intro f
    change ‖modalAxialL2Value ψ f‖ ≤ ‖ψ‖*‖f‖
    rw [← fourierBasis.repr.norm_map]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hp : 0 < (2:ENNReal).toReal := by norm_num
    have h := lp.hasSum_norm hp (fourierBasis.repr (modalAxialL2Value ψ f))
    have hNorm : HasSum (fun r => ‖modalAxialCoeff ψ f r‖^2)
        (‖fourierBasis.repr (modalAxialL2Value ψ f)‖^2) := by
      simpa only [fourierBasis_repr,modalAxialL2Value_coeff,ENNReal.toReal_ofNat,Real.rpow_two] using h
    have hF := ((axialL2Projection_norm_hasSum f).mul_left (‖ψ‖^2))
    rw [← hNorm.tsum_eq,mul_pow,← hF.tsum_eq]
    apply hNorm.summable.tsum_le_tsum _ hF.summable
    intro r
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (modalAxialCoeff_norm_le ψ f r) 2)

theorem modalAxialExtract_coeff (ψ : TransverseL2) (f : CellL2) (r : ℤ) :
    fourierCoeff (modalAxialExtract ψ f) r = modalAxialCoeff ψ f r :=
  modalAxialL2Value_coeff ψ f r

/-- Fourier differentiation commutes with this weighted modal projection
on the actual physical Sobolev graph. -/
theorem modalAxialExtract_axial_momentum_coeff (ψ : TransverseL2) (u : formGraph 0) (r : ℤ) :
    fourierCoeff (modalAxialExtract ψ (formGraphGrad 0 0 u)) r =
      ((2*Real.pi*(r:ℝ):ℝ):ℂ)*fourierCoeff (modalAxialExtract ψ (formGraphValue 0 u)) r := by
  have hg := axialProjection_first_grad 0 r u
  rw [axialProjection_grad,axialProjection_value] at hg
  simp only [Pi.zero_apply,add_zero] at hg
  rw [modalAxialExtract_coeff,modalAxialExtract_coeff,modalAxialCoeff,modalAxialCoeff,
    ← sectorValue_project r (formGraphGrad 0 0 u),hg,map_smul,sectorValue_project,inner_smul_right]

/-- Completeness of the transverse modal tests separates the original
physical function and hence the weak graph. -/
theorem graph_eq_zero_of_modalAxialExtract_eq_zero {ι : Type*} (ψ : ι → TransverseL2)
    (hBasis : ∀ v : TransverseL2, (∀ i, inner ℂ (ψ i) v = 0) → v = 0)
    (u : formGraph 0)
    (hZero : ∀ i, modalAxialExtract (ψ i) (formGraphValue 0 u) = 0) : u = 0 := by
  apply formGraph_zero_of_value_zero 0
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have hSec : transverseSectorForcing (n 0) (formGraphValue 0 u) = 0 := by
    apply hBasis
    intro i
    rw [← modalAxialCoeff_eq,← modalAxialExtract_coeff,hZero i]
    simp only [← fourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  simp only [mFourierBasis_repr]
  rw [← transverseSectorForcing_coeff (n 0) _ n rfl,hSec]
  simp only [← mFourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]

end PeriodicAcoustic.Class69
