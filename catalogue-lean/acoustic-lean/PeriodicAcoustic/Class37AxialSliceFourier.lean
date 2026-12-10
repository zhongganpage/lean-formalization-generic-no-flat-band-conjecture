import PeriodicAcoustic.Class37AxialOffBlock
import Mathlib.MeasureTheory.Integral.Prod

/-! A global axial Fourier degree bound is an exact degree bound on
every physical circle slice. Continuity removes exceptional slices. -/

noncomputable section

set_option maxHeartbeats 900000

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace
local instance axialSliceCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance axialSliceCircleOpenPositive : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure

/-- Insert a physical axial circle coordinate before the transverse point. -/
def axialCirclePoint (t : UnitAddCircle) (y : TransverseCell) : Cell := Fin.cases t y

private theorem continuous_axialCirclePoint : Continuous (fun z : UnitAddCircle × TransverseCell => axialCirclePoint z.1 z.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

private theorem continuous_axialCirclePoint_swap : Continuous (fun z : TransverseCell × UnitAddCircle => axialCirclePoint z.2 z.1) :=
  continuous_axialCirclePoint.comp continuous_swap

/-- The ordinary one-dimensional Fourier coefficient on one axial slice. -/
def axialSliceFourierCoeff (α : Cell → ℝ) (y : TransverseCell) (j : ℤ) : ℂ :=
  fourierCoeff (fun t : UnitAddCircle => (α (axialCirclePoint t y) : ℂ)) j

theorem axialSliceFourierCoeff_continuous (α : Cell → ℝ) (hα : Continuous α) (j : ℤ) :
    Continuous (fun y => axialSliceFourierCoeff α y j) := by
  let F (y : TransverseCell) (t : UnitAddCircle) := fourier (-j) t * (α (axialCirclePoint t y) : ℂ)
  have hF : Continuous F.uncurry :=
    ((fourier (-j)).continuous.comp continuous_snd).mul
      ((Complex.continuous_ofReal.comp hα).comp continuous_axialCirclePoint_swap)
  change Continuous (fun y => ∫ t, F y t)
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous hF isCompact_univ

private theorem axialCirclePoint_eq_symm (t : UnitAddCircle) (y : TransverseCell) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0).symm (t,y) = axialCirclePoint t y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]

private theorem mFourier_axialCirclePoint (j : ℤ) (m : Fin 2 → ℤ) (t : UnitAddCircle) (y : TransverseCell) :
    mFourier (-(Fin.cases j m)) (axialCirclePoint t y) = fourier (-j) t * mFourier (-m) y := by
  rw [show -(Fin.cases j m : Index) = Fin.cases (-j) (-m) from by
    funext i; refine Fin.cases rfl (fun _ => rfl) i]
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,axialCirclePoint]

/-- Fubini in the physical axial circle, with the normalized product measure. -/
theorem integral_axialCirclePoint (F : Cell → ℂ) (hF : Integrable F) :
    (∫ x, F x) = ∫ y : TransverseCell, ∫ t : UnitAddCircle, F (axialCirclePoint t y) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have he : MeasurePreserving e (volume : Measure Cell)
      ((volume : Measure UnitAddCircle).prod (volume : Measure TransverseCell)) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  have hFp := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  rw [← he.symm.integral_comp e.symm.measurableEmbedding F]
  simpa only [e,axialCirclePoint_eq_symm] using integral_prod_symm (fun z => F (e.symm z)) hFp

/-- Fourier transformation in the transverse coordinates of a slice
coefficient recovers exactly the global coefficient. -/
theorem mFourierCoeff_axialSliceFourierCoeff (α : Cell → ℝ) (hα : Continuous α) (j : ℤ) (m : Fin 2 → ℤ) :
    mFourierCoeff (fun y => axialSliceFourierCoeff α y j) m = axialProfileCoeff α (Fin.cases j m) := by
  let n : Index := Fin.cases j m
  let χ : C(Cell,ℂ) := mFourier (-n)
  let F : Cell → ℂ := fun x => χ x * (α x : ℂ)
  have hαC : Continuous (fun x : Cell => (α x : ℂ)) := Complex.continuous_ofReal.comp hα
  have hFc : Continuous F := χ.continuous.mul hαC
  have hF : Integrable F := hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hInt := integral_axialCirclePoint F hF
  change (∫ y : TransverseCell, mFourier (-m) y • axialSliceFourierCoeff α y j) = ∫ x, χ x • (α x : ℂ)
  simp only [smul_eq_mul]
  change _ = ∫ x, F x
  rw [hInt]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have hp (t : UnitAddCircle) : F (axialCirclePoint t y) =
      mFourier (-m) y * (fourier (-j) t * (α (axialCirclePoint t y) : ℂ)) := by
    simp only [F,χ,n,mFourier_axialCirclePoint]
    ring
  simp_rw [hp,integral_const_mul,axialSliceFourierCoeff,fourierCoeff,smul_eq_mul]
  rfl

/-- A finite global axial Fourier degree excludes all higher modes on
each circle slice, with no restriction on transverse frequencies. -/
theorem axialSliceFourierCoeff_eq_zero_of_degree {α : Cell → ℝ} (hα : Continuous α)
    {M : ℕ} (hdegree : AxialProfileDegree M α) (y : TransverseCell) {j : ℤ} (hj : (M : ℤ) < |j|) :
    axialSliceFourierCoeff α y j = 0 := by
  change ∀ (n : Index), (M : ℤ) < |n 0| → axialProfileCoeff α n = 0 at hdegree
  let f : C(TransverseCell,ℂ) := ⟨fun z => axialSliceFourierCoeff α z j, axialSliceFourierCoeff_continuous α hα j⟩
  let fl := f.toLp 2 (volume : Measure TransverseCell) ℂ
  have hcoeff (m : Fin 2 → ℤ) : mFourierCoeff f m = 0 := by
    change mFourierCoeff (fun z => axialSliceFourierCoeff α z j) m = 0
    have hjm : (M : ℤ) < |(Fin.cases j m : Index) 0| := hj
    have hgm := hdegree (Fin.cases j m) hjm
    exact (mFourierCoeff_axialSliceFourierCoeff α hα j m).trans hgm
  have hfl : fl = 0 := by
    apply (mFourierBasis (d := Fin 2)).repr.injective
    rw [map_zero]
    apply lp.ext
    funext m
    rw [mFourierBasis_repr,mFourierCoeff_toLp]
    exact hcoeff m
  have hf : f = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (volume : Measure TransverseCell)
    rw [map_zero]
    exact hfl
  exact congrArg (fun g : C(TransverseCell,ℂ) => g y) hf

/-- Each slice is exactly its finite Fourier polynomial, pointwise on the
circle. No regularity of a spectral factor in the transverse point is needed. -/
theorem axialSlice_eq_fourierPolynomial_of_degree {α : Cell → ℝ} (hα : Continuous α)
    {M : ℕ} (hdegree : AxialProfileDegree M α) (y : TransverseCell) (t : UnitAddCircle) :
    (α (axialCirclePoint t y) : ℂ) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), axialSliceFourierCoeff α y j * fourier j t := by
  let S := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let f : C(UnitAddCircle,ℂ) :=
    ⟨fun t => (α (axialCirclePoint t y) : ℂ),
      (Complex.continuous_ofReal.comp hα).comp (continuous_axialCirclePoint.comp (continuous_id.prodMk continuous_const))⟩
  have hzero (j : ℤ) (hj : j ∉ S) : fourierCoeff f j = 0 := by
    have hj' : (M : ℤ) < |j| := lt_of_not_ge fun h => hj (Finset.mem_Icc.mpr (abs_le.mp h))
    exact axialSliceFourierCoeff_eq_zero_of_degree hα hdegree y hj'
  have hs : Summable (fourierCoeff f) := summable_of_ne_finset_zero hzero
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := f) hs t
  have heq : (∑' j : ℤ, fourierCoeff f j • fourier j t) = ∑ j ∈ S, fourierCoeff f j • fourier j t :=
    tsum_eq_sum (s := S) (fun j hj => by rw [hzero j hj,zero_smul])
  exact (hsum.tsum_eq.symm.trans heq).trans (by simp only [smul_eq_mul]; rfl)

end PeriodicAcoustic.Class37
