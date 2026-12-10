import PeriodicAcoustic.Class69CircleProfileMultiplier
import PeriodicAcoustic.Class69SeparatedWeightedData

/-! Exact weighted modal coefficients and the actual circle
multiplication of every separated axial profile. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

open Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem weightedTransverseTest_memLp (m : C(TransverseCell,ℝ)) (ψ : TransverseL2) :
    MemLp (fun y => (m y:ℂ)*ψ y) 2 (volume : Measure TransverseCell) := by
  apply (Lp.memLp ψ).of_le_mul
    ((Complex.continuous_ofReal.comp m.continuous).aestronglyMeasurable.mul (Lp.memLp ψ).1) (c := ‖m‖)
  exact Eventually.of_forall fun y => by
    change ‖(m y:ℂ)*ψ y‖ ≤ ‖m‖*‖ψ y‖
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (m.norm_coe_le_norm y) (norm_nonneg _)

/-- Represent the weighted transverse pairing in ordinary L². -/
def weightedTransverseTest (m : C(TransverseCell,ℝ)) (ψ : TransverseL2) : TransverseL2 :=
  (weightedTransverseTest_memLp m ψ).toLp _

theorem inner_weightedTransverseTest (m : C(TransverseCell,ℝ)) (ψ g : TransverseL2) :
    inner ℂ (weightedTransverseTest m ψ) g = transverseWeightedPair m ψ g := by
  rw [L2.inner_def,transverseWeightedPair]
  apply integral_congr_ae
  filter_upwards [(weightedTransverseTest_memLp m ψ).coeFn_toLp] with x hx
  change weightedTransverseTest m ψ x = (m x:ℂ)*ψ x at hx
  rw [hx,RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

private theorem sectorForcing_project_on (r m : ℤ) (f : CellL2) :
    transverseSectorForcing r (axialL2Projection m f) =
      if r = m then transverseSectorForcing r f else 0 := by
  apply transverseL2Lift.injective
  by_cases h : r = m
  · subst m
    rw [ite_eq_left rfl,← axialTraceToZero_eq_transverseSectorForcing,
      ← axialTraceToZero_eq_transverseSectorForcing,axialTraceToZero_of_same_row]
  · rw [ite_eq_right h,← axialTraceToZero_eq_transverseSectorForcing,
      axialTraceToZero_of_other_row h,map_zero]

/-- Extracting a single physical axial row gives its exact scalar
Fourier mode, with the actual transverse coefficient. -/
theorem modalAxialExtract_projected (ψ : TransverseL2) (m : ℤ) (f : CellL2) :
    modalAxialExtract ψ (axialL2Projection m f) = modalAxialCoeff ψ f m • fourierBasis m := by
  apply fourierBasis.repr.injective
  apply lp.ext
  funext r
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,HilbertBasis.repr_self,lp.single_apply,
    Pi.single_apply,smul_eq_mul]
  rw [fourierBasis_repr,modalAxialExtract_coeff,modalAxialCoeff_eq,sectorForcing_project_on]
  by_cases h : r = m
  · subst r
    rw [ite_eq_left rfl,ite_eq_left rfl,mul_one,modalAxialCoeff_eq]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,inner_zero_right]

namespace SeparatedFieldData

variable {ι : Type*} [Fintype ι] (d : SeparatedFieldData ι)

def modalAxialPotential (E : ℝ) (eig : ι → ℝ) : C(UnitAddCircle,ℝ) :=
  (∑ q, eig q • d.transverseTime q)-E • d.axialDensity

def modalPotentialOperator (E : ℝ) (eig : ι → ℝ) : AxialCircleL2 →L[ℂ] AxialCircleL2 :=
  axialCircleProfileMultiplier (d.modalAxialPotential E eig)

theorem modalPotentialOperator_ae (E : ℝ) (eig : ι → ℝ) (f : AxialCircleL2) :
    ∀ᵐ t ∂(volume : Measure UnitAddCircle),
      d.modalPotentialOperator E eig f t = (d.modalAxialPotential E eig t:ℂ)*f t :=
  axialCircleProfileMultiplier_ae _ _

private theorem modalAxialPotential_coeff (E : ℝ) (eig : ι → ℝ) (n : ℤ) :
    fourierCoeff (fun t => (d.modalAxialPotential E eig t:ℂ)) n =
      (∑ q, (eig q:ℂ)*fourierCoeff (fun t => (d.transverseTime q t:ℂ)) n)-
        (E:ℂ)*fourierCoeff (fun t => (d.axialDensity t:ℂ)) n := by
  let f (q : ι) (t : UnitAddCircle) := (eig q:ℂ)*(d.transverseTime q t:ℂ)
  let g (t : UnitAddCircle) := -(E:ℂ)*(d.axialDensity t:ℂ)
  have hf (q : ι) : Integrable (f q) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (Complex.continuous_ofReal.comp (d.transverseTime q).continuous))
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul (Complex.continuous_ofReal.comp d.axialDensity.continuous))
      (HasCompactSupport.of_compactSpace _)
  have hFun : (fun t => (d.modalAxialPotential E eig t:ℂ)) = (∑ q, f q)+g := by
    funext t
    simp [modalAxialPotential,ContinuousMap.sum_apply,smul_eq_mul,f,g,sub_eq_add_neg]
  rw [hFun,fourierCoeff.add (integrable_finsetSum' _ (fun q _ => hf q)) hg,
    fourierCoeff.sum _ _ (fun q _ => hf q)]
  simp only [Pi.add_apply,Finset.sum_apply,f,g,fourierCoeff.const_mul]
  ring

theorem modalPotentialOperator_mode_coeff (E : ℝ) (eig : ι → ℝ) (c : ℂ) (r m : ℤ) :
    fourierCoeff (d.modalPotentialOperator E eig (c • fourierBasis m)) r =
      (∑ q, (eig q:ℂ)*fourierCoeff (fun t => (d.transverseTime q t:ℂ)) (r-m)*c)-
        (E:ℂ)*fourierCoeff (fun t => (d.axialDensity t:ℂ)) (r-m)*c := by
  rw [modalPotentialOperator,axialCircleProfileMultiplier_mode_coeff,modalAxialPotential_coeff,
    sub_mul,Finset.sum_mul]

end SeparatedFieldData

end PeriodicAcoustic.Class69
