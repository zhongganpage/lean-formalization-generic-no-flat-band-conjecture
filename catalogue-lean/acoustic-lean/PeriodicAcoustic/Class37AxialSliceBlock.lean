import PeriodicAcoustic.Class37AxialSliceFourier
import PeriodicAcoustic.Class37CentralSectorGauge
import PeriodicAcoustic.Class37OuterAxialGap

/-! Exact axial multiplier blocks in a transverse section. The norm
bound uses the supremum of the single physical slice coefficient. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem axialL2Projection_eq_of_supported {r : ℤ} {f : CellL2}
    (hf : AxialL2SupportedOn ({r} : Set ℤ) f) : axialL2Projection r f = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · exact ite_eq_left hn
  · rw [ite_eq_right hn,hf n hn]

private theorem charMul_cancel_opposite (n : Index) (f : CellL2) :
    charMul n (charMul (-n) f) = f := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext m
  simp only [mFourierBasis_repr,charMul_coeff,sub_neg_eq_add,sub_add_cancel]

private theorem axialSectorForcing_ae {r : ℤ} {f : CellL2}
    (hf : AxialL2SupportedOn ({r} : Set ℤ) f) :
    ∀ᵐ x ∂(volume : Measure Cell), f x = fourier r (x 0)*transverseSectorForcing r f (transversePoint x) := by
  let v := transverseSectorForcing r f
  let Jr := axialSectorCharacter r
  have he : f = charMul Jr (transverseL2Lift v) := by
    rw [transverseL2Lift_sectorForcing,charMul_cancel_opposite,axialL2Projection_eq_of_supported hf]
  filter_upwards [charMul_ae Jr (transverseL2Lift v),transverseL2Lift_ae v] with x hχ hv
  have hJ : mFourier Jr x = fourier r (x 0) := by
    simp [Jr,mFourier,axialSectorCharacter,Fin.prod_univ_succ]
  change f x = fourier r (x 0)*v (transversePoint x)
  rw [he,hχ,hv,hJ]

/-- The physical pairing between two axial labels is multiplication by
the corresponding slice Fourier coefficient in transverse variables. -/
theorem axialProfileMultiplier_pair_eq_slice (α : Cell → ℝ) (hα : Continuous α)
    {r m : ℤ} {f g : CellL2} (hf : AxialL2SupportedOn ({r} : Set ℤ) f)
    (hg : AxialL2SupportedOn ({m} : Set ℤ) g) :
    inner ℂ f (axialProfileMultiplier α hα g) =
      ∫ y : TransverseCell, axialSliceFourierCoeff α y (r-m)*
        (conj (transverseSectorForcing r f y)*transverseSectorForcing m g y) := by
  let v := transverseSectorForcing r f
  let w := transverseSectorForcing m g
  let χ (x : Cell) := fourier (-(r-m)) (x 0)
  let W (x : Cell) := (χ x*(α x : ℂ))*(conj (v (transversePoint x))*w (transversePoint x))
  let T := axialProfileMultiplier α hα
  have hW : (fun x : Cell => inner ℂ (f x) ((T g) x)) =ᵐ[volume] W := by
    filter_upwards [axialSectorForcing_ae (r := r) (f := f) hf,axialSectorForcing_ae (r := m) (f := g) hg,
      fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g]
      with x hf' hg' hmul
    change (T g) x = (α x : ℂ)*g x at hmul
    rw [hmul,hf',hg']
    simp only [RCLike.inner_apply,map_mul,← fourier_neg (n := r),W,χ]
    rw [show -(r-m) = -r+m by omega,fourier_add]
    ring
  rw [L2.inner_def,integral_congr_ae hW,integral_axialCirclePoint W ((L2.integrable_inner f (T g)).congr hW)]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hy (t : UnitAddCircle) : transversePoint (axialCirclePoint t y) = y := by
    funext j
    rfl
  simp only [W,χ,hy,axialCirclePoint,Fin.cases_zero]
  rw [integral_mul_const]
  rfl

/-- No transverse Fourier summation is needed for the operator bound on
one axial multiplier block. -/
theorem axialProfileMultiplier_inner_le_axialSliceEnvelope (α : Cell → ℝ) (hα : Continuous α)
    (e : ℤ → ℝ) (he : ∀ y j, ‖axialSliceFourierCoeff α y j‖ ≤ e j)
    {r m : ℤ} {f g : CellL2} (hf : AxialL2SupportedOn ({r} : Set ℤ) f)
    (hg : AxialL2SupportedOn ({m} : Set ℤ) g) :
    ‖inner ℂ f (axialProfileMultiplier α hα g)‖ ≤ e (r-m)*‖f‖*‖g‖ := by
  let v := transverseSectorForcing r f
  let w := transverseSectorForcing m g
  let C := fun y => axialSliceFourierCoeff α y (r-m)
  have hC := axialSliceFourierCoeff_continuous α hα (r-m)
  have hprod : MemLp (fun y => C y*w y) 2 volume := by
    apply (Lp.memLp w).of_le_mul (hC.aestronglyMeasurable.mul (Lp.memLp w).1) (c := e (r-m))
    refine Eventually.of_forall fun y => ?_
    change ‖C y*w y‖ ≤ e (r-m)*‖w y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (he y (r-m)) (norm_nonneg _)
  let z := hprod.toLp _
  have hz : ‖z‖ ≤ e (r-m)*‖w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hprod.coeFn_toLp] with y hy
    change z y = C y*w y at hy
    rw [hy,norm_mul]
    exact mul_le_mul_of_nonneg_right (he y (r-m)) (norm_nonneg _)
  have hpair : inner ℂ f (axialProfileMultiplier α hα g) = inner ℂ v z := by
    rw [axialProfileMultiplier_pair_eq_slice α hα hf hg,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hprod.coeFn_toLp] with y hy
    change z y = C y*w y at hy
    rw [hy]
    change C y*(conj (v y)*w y) = inner ℂ (v y) (C y*w y)
    simp only [RCLike.inner_apply]
    ring
  have hvnorm : ‖v‖ = ‖f‖ := by
    rw [norm_transverseSectorForcing,axialL2Projection_eq_of_supported hf]
  have hwnorm : ‖w‖ = ‖g‖ := by
    rw [norm_transverseSectorForcing,axialL2Projection_eq_of_supported hg]
  rw [hpair]
  calc
    _ ≤ ‖v‖*‖z‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖*(e (r-m)*‖w‖) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _ = _ := by rw [hvnorm,hwnorm]; ring

end PeriodicAcoustic.Class37
