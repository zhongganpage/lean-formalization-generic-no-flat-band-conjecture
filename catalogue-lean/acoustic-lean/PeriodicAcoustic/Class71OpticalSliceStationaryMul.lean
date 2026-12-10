import PeriodicAcoustic.Class71OpticalSliceMultiplier
import PeriodicAcoustic.Class71OpticalTorusSign

/-! An axially stationary multiplier acts on every optical coefficient
by the same transverse scalar. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem opticalSliceCoefficients_mul_stationary_ae (b : C(Cell,ℝ)) (hb : AxiallyStationary b)
    (B : TransverseCell → ℝ) (hB : ∀ t y, b (axialCirclePoint t y) = B y) (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalSliceCoefficients (realProfileMul b f) y = (B y : ℂ) • opticalSliceCoefficients f y := by
  let T := realProfileMul b
  have hFourier (y : TransverseCell) : axialSliceFourierCoeff b y 0 = (B y : ℂ) := by
    simp [axialSliceFourierCoeff,fourierCoeff,hB]
  have hPr (n : ℤ) :
      transverseSectorForcing n (T f) = transverseSectorForcing n (T (axialL2Projection n f)) := by
    unfold transverseSectorForcing
    have hPi (v : CellL2) := realProfileMul_commutes_axialProjection b hb n v
    rw [← hPi f,← hPi (axialL2Projection n f),axialL2Projection_idempotent]
  have hCoeff (n : ℤ) : ∀ᵐ y ∂(volume : Measure TransverseCell),
      transverseSectorForcing n (T f) y = (B y : ℂ)*transverseSectorForcing n f y := by
    rw [hPr]
    filter_upwards [opticalSliceMultiplier_block_ae b f n n] with y hy
    rw [sub_self,hFourier] at hy
    exact hy
  filter_upwards [ae_all_iff.mpr hCoeff,opticalSliceCoefficients_apply_ae (T f),opticalSliceCoefficients_apply_ae f]
    with y h h1 h2
  apply lp.ext
  funext n
  change opticalSliceCoefficients (T f) y n = _
  simp only [h1,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,h2,h]

theorem opticalSliceCoefficients_finsetSum_ae {ι : Type*} (J : Finset ι) (F : ι → CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalSliceCoefficients (∑ i ∈ J, F i) y = ∑ i ∈ J, opticalSliceCoefficients (F i) y := by
  have hCoef (n : ℤ) :
      ∀ᵐ y ∂(volume : Measure TransverseCell),
        transverseSectorForcing n (∑ i ∈ J, F i) y = ∑ i ∈ J, transverseSectorForcing n (F i) y := by
    simp only [← opticalSectorForcingCLM_apply,map_sum]
    exact (Lp.coeFn_finsetSum J (fun i => opticalSectorForcingCLM n (F i))).mono
      (fun y hy => hy.trans (Finset.sum_apply y J _))
  have hY : ∀ᵐ y ∂(volume : Measure TransverseCell), ∀ i ∈ J, ∀ n : ℤ,
      opticalSliceCoefficients (F i) y n = transverseSectorForcing n (F i) y := by
    filter_upwards [ae_all_iff.mpr (fun i : {i // i ∈ J} => opticalSliceCoefficients_apply_ae (F i))] with y hy
    exact fun i hi => hy ⟨i,hi⟩
  filter_upwards [ae_all_iff.mpr hCoef,opticalSliceCoefficients_apply_ae (∑ i ∈ J, F i),hY] with y h h1 h2
  apply lp.ext
  funext n
  rw [h1,h,lp.coeFn_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => (h2 i hi n).symm

theorem HarmonicAxialOpticalSignData.pullback_commutes_stationary {b : C(Cell,ℝ)}
    (D : HarmonicAxialOpticalSignData b) (a : C(Cell,ℝ)) (ha : AxiallyStationary a) (f : CellL2) :
    D.U (realProfileMul a f) = realProfileMul a (D.U f) := by
  apply Lp.ext
  filter_upwards [D.hU (realProfileMul a f),D.hU f,realProfileMul_ae a (D.U f),
    D.hF.ae (realProfileMul_ae a f)] with x h1 h2 h3 h4
  change realProfileMul a f (displacementMap D.forward x) =
    (a (displacementMap D.forward x) : ℂ)*f (displacementMap D.forward x) at h4
  rw [h1,h3,h2,h4,D.stationary_value a ha]
  ring

end PeriodicAcoustic.Class71

