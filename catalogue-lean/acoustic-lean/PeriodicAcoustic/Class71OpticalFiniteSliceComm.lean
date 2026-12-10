import PeriodicAcoustic.Class71OpticalSliceMultiplier
import PeriodicAcoustic.Class71OpticalAxialSliceMatrix
import PeriodicAcoustic.Class71OpticalHorizontalPullback

/-! The optical first-order commutator acts by the literal signed slice
matrix on each finite axial panel of the physical graph. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43 Class60 Class66

attribute [local instance] circleHaarMeasureSpace

private def opticalAxialMomentumCLM : formGraph 0 →L[ℂ] CellL2 :=
  formGraphGrad 0 0 + (Real.pi : ℂ) • formGraphValue 0

private def opticalAxialFirstOrderCLM (a q : C(Cell,ℝ)) : formGraph 0 →L[ℂ] CellL2 :=
  (realProfileMul a).comp opticalAxialMomentumCLM +
    (-Complex.I) • (realProfileMul q).comp (formGraphValue 0)

private theorem opticalAxialFirstOrderCLM_apply (a q : C(Cell,ℝ)) (u : formGraph 0) :
    opticalAxialFirstOrderCLM a q u = opticalAxialFirstOrderTerm a q u := rfl

def opticalAxialFirstOrderCommCLM (a q : C(Cell,ℝ)) : formGraph 0 →L[ℂ] CellL2 :=
  (opticalAxialFirstOrderCLM a q).comp opticalFourierSignGraph -
    opticalFourierSignL2.comp (opticalAxialFirstOrderCLM a q)

theorem opticalAxialFirstOrderCommCLM_apply (a q : C(Cell,ℝ)) (u : formGraph 0) :
    opticalAxialFirstOrderCommCLM a q u =
      opticalAxialFirstOrderTerm a q (matchedAxialGraphSign (1/2) u) -
        opticalFourierSignL2 (opticalAxialFirstOrderTerm a q u) := rfl

private theorem opticalProjection_momentum (m : ℤ) (u : formGraph 0) :
    opticalAxialMomentumCLM (axialProjection m u) =
      ((2*Real.pi*axialMomentum (1/2) m : ℝ) : ℂ) • axialL2Projection m (formGraphValue 0 u) := by
  simp only [opticalAxialMomentumCLM,add_apply,smul_apply,axialProjection_first_grad,Pi.zero_apply,add_zero]
  change ((2*Real.pi*m : ℝ) : ℂ) • formGraphValue 0 (axialProjection m u) +
    (Real.pi : ℂ) • formGraphValue 0 (axialProjection m u) = _
  rw [← add_smul,← Complex.ofReal_add,(axialProjection_value 0 m u)]
  congr 1
  unfold Class60.axialMomentum
  push_cast
  ring

private theorem opticalSectorForcing_fourierSign (n : ℤ) (f : CellL2) :
    opticalSectorForcingCLM n (opticalFourierSignL2 f) =
      (axialMomentumSign (1/2) n : ℂ) • opticalSectorForcingCLM n f := by
  have h :
      axialL2Projection n (opticalFourierSignL2 f) =
        (axialMomentumSign (1/2) n : ℂ) • axialL2Projection n f := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext k
    simp only [mFourierBasis_repr]
    simp_rw [← coefficientCLM_apply]
    rw [map_smul]
    simp only [coefficientCLM_apply,axialL2Projection_coeff,opticalFourierSignL2_coeff,smul_eq_mul]
    by_cases hk : k 0 = n <;> simp [hk]
  rw [opticalSectorForcingCLM_apply,opticalSectorForcingCLM_apply]
  apply transverseL2Lift.injective
  rw [map_smul,transverseL2Lift_sectorForcing,transverseL2Lift_sectorForcing,h]
  have hs (c : ℂ) (v : CellL2) (k : Index) : mFourierCoeff (c • v) k = c*mFourierCoeff v k := by
    simpa only [coefficientCLM_apply,smul_eq_mul] using (coefficientCLM k).map_smul c v
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext k
  simp only [mFourierBasis_repr,hs,charMul_coeff]

private theorem opticalFirstOrder_block_ae (a q : C(Cell,ℝ)) (n m : ℤ) (u : formGraph 0) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalSectorForcingCLM n (opticalAxialFirstOrderCLM a q (axialProjection m u)) y =
        (((2*Real.pi*axialMomentum (1/2) m : ℝ) : ℂ)*axialSliceFourierCoeff a y (n-m) -
          Complex.I*axialSliceFourierCoeff q y (n-m))*transverseSectorForcing m (formGraphValue 0 u) y := by
  let F := opticalSectorForcingCLM n
  let f := formGraphValue 0 u
  let w := axialL2Projection m f
  let A := F (realProfileMul a w)
  let B := F (realProfileMul q w)
  let p : ℂ := ((2*Real.pi*axialMomentum (1/2) m : ℝ) : ℂ)
  have h : F (opticalAxialFirstOrderCLM a q (axialProjection m u)) = p • A + (-Complex.I) • B := by
    simp only [F,p,A,B,f,w,opticalAxialFirstOrderCLM,add_apply,smul_apply,
      ContinuousLinearMap.comp_apply,opticalProjection_momentum,axialProjection_value,map_smul,map_add]
  change ∀ᵐ y ∂(volume : Measure TransverseCell), F (opticalAxialFirstOrderCLM a q (axialProjection m u)) y = _
  rw [h]
  filter_upwards [Lp.coeFn_add (p • A) ((-Complex.I) • B),Lp.coeFn_smul p A,Lp.coeFn_smul (-Complex.I) B,
    opticalSliceMultiplier_block_ae a f n m,opticalSliceMultiplier_block_ae q f n m]
    with y h1 h2 h3 h4 h5
  change A y = _ at h4
  change B y = _ at h5
  rw [h1,Pi.add_apply,h2,h3,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h4,h5]
  change p*(axialSliceFourierCoeff a y (n-m)*transverseSectorForcing m f y) +
      -Complex.I*(axialSliceFourierCoeff q y (n-m)*transverseSectorForcing m f y) =
    (p*axialSliceFourierCoeff a y (n-m)-Complex.I*axialSliceFourierCoeff q y (n-m))*
      transverseSectorForcing m f y
  ring

set_option maxHeartbeats 800000 in
theorem opticalSliceFirstOrderComm_finite_ae
    (a q : C(Cell,ℝ)) (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) (n : ℤ) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      transverseSectorForcing n (opticalAxialFirstOrderCommCLM a q u) y =
        ∑ m ∈ J, opticalAxialSliceCommMatrix a q y n m*transverseSectorForcing m (formGraphValue 0 u) y := by
  let F := opticalSectorForcingCLM n
  let T := opticalAxialFirstOrderCLM a q
  let s (m : ℤ) : ℂ := (axialMomentumSign (1/2) m : ℂ)
  let Y (m : ℤ) := F (T (axialProjection m u))
  have hT₁ : T (matchedAxialGraphSign (1/2) u) = ∑ m ∈ J, s m • T (axialProjection m u) := by
    rw [matchedAxialGraphSign_finite (1/2) J u hu]
    simp only [map_sum,map_smul,s]
  have hT₀ : T u = ∑ m ∈ J, T (axialProjection m u) := by
    rw [← map_sum,finiteAxialGraphSum J u hu]
  have h : F (opticalAxialFirstOrderCommCLM a q u) = ∑ m ∈ J, (s m-s n) • Y m := by
    change F (T (matchedAxialGraphSign (1/2) u)-opticalFourierSignL2 (T u)) = _
    rw [map_sub,hT₁,opticalSectorForcing_fourierSign,hT₀,map_sum,map_sum]
    simp only [map_smul,Finset.smul_sum,← Finset.sum_sub_distrib,sub_smul,s,Y,F]
  change ∀ᵐ y ∂(volume : Measure TransverseCell), F (opticalAxialFirstOrderCommCLM a q u) y = _
  rw [h]
  filter_upwards [Lp.coeFn_finsetSum J (fun m => (s m-s n) • Y m),
    ae_all_iff.mpr (fun m => Lp.coeFn_smul (s m-s n) (Y m)),
    ae_all_iff.mpr (fun m => opticalFirstOrder_block_ae a q n m u)] with y h1 h2 h3
  rw [h1,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  have h3' := h3 m
  change Y m y = _ at h3'
  rw [h2 m,Pi.smul_apply,smul_eq_mul,h3']
  unfold opticalAxialSliceCommMatrix
  dsimp only [s]
  simp only [Complex.ofReal_sub,mul_assoc]

end PeriodicAcoustic.Class71

