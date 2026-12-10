import PeriodicAcoustic.Class37AxialSliceFourier
import PeriodicAcoustic.SmoothScalarConductivity

/-! Actual one-dimensional Fourier coefficients control the size of a
smooth perturbation and its first axial derivative. The estimate also
applies to an infinite tail with a summable first moment. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class36

open Class43 Class37

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure

private theorem continuousTransverse_eq_of_coeff (f g : C(TransverseCell,ℂ))
    (h : ∀ m, mFourierCoeff f m = mFourierCoeff g m) : f = g := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (volume : Measure TransverseCell)
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext m
  rw [mFourierBasis_repr,mFourierBasis_repr,mFourierCoeff_toLp,mFourierCoeff_toLp]
  exact h m

/-- Physical differentiation in the axial coordinate multiplies the
actual slice coefficient by its axial Fourier momentum. -/
theorem axialSliceFourierCoeff_realCoordinateDeriv (r : Cell → ℝ)
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (j : ℤ) (y : TransverseCell) :
    axialSliceFourierCoeff (realCoordinateDeriv 0 r) y j =
      (((2*Real.pi*(j : ℝ) : ℝ) : ℂ)*Complex.I)*axialSliceFourierCoeff r y j := by
  let ω : ℂ := (((2*Real.pi*(j : ℝ) : ℝ) : ℂ)*Complex.I)
  have hrc : Continuous r := Complex.continuous_re.comp hr.continuous
  have hdc : Continuous (realCoordinateDeriv 0 r) := by
    have h := (hr.coordinateDerivative 0).continuous
    rw [coordinateDeriv_ofReal r hr 0] at h
    exact Complex.continuous_re.comp h
  let f : C(TransverseCell,ℂ) := ⟨fun y => axialSliceFourierCoeff (realCoordinateDeriv 0 r) y j,
    axialSliceFourierCoeff_continuous _ hdc j⟩
  let g : C(TransverseCell,ℂ) := ⟨fun y => ω*axialSliceFourierCoeff r y j,
    continuous_const.mul (axialSliceFourierCoeff_continuous _ hrc j)⟩
  have heq : f = g := by
    apply continuousTransverse_eq_of_coeff
    intro m
    change mFourierCoeff (fun y => axialSliceFourierCoeff (realCoordinateDeriv 0 r) y j) m =
      mFourierCoeff (fun y => ω*axialSliceFourierCoeff r y j) m
    have hmul : mFourierCoeff (fun y => ω*axialSliceFourierCoeff r y j) m =
        ω*mFourierCoeff (fun y => axialSliceFourierCoeff r y j) m := by
      simp only [mFourierCoeff,smul_eq_mul,← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by ring
    rw [hmul,mFourierCoeff_axialSliceFourierCoeff r hrc,
      mFourierCoeff_axialSliceFourierCoeff _ hdc]
    unfold axialProfileCoeff
    rw [← coordinateDeriv_ofReal r hr]
    simpa only [Fin.cases_zero,ω] using hr.fourier_coordinateDeriv 0 (Fin.cases j m)
  exact congrArg (fun F : C(TransverseCell,ℂ) => F y) heq

private theorem abs_profile_le_of_slice_coeff (r : Cell → ℝ) (hc : Continuous r)
    (w : ℤ → ℝ) (hs : Summable w)
    (hcoeff : ∀ y j, ‖axialSliceFourierCoeff r y j‖ ≤ w j) (x : Cell) :
    |r x| ≤ ∑' j, w j := by
  let y := transversePoint x
  let t := x 0
  have hx : axialCirclePoint t y = x := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  let f : C(UnitAddCircle,ℂ) := ⟨fun z => (r (axialCirclePoint z y) : ℂ),
    (Complex.continuous_ofReal.comp hc).comp (continuous_pi fun i =>
      Fin.cases continuous_id (fun _ => continuous_const) i)⟩
  have hF : Summable (fun j : ℤ => ‖fourierCoeff f j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hcoeff y) hs
  have hh := has_pointwise_sum_fourier_series_of_summable (f := f) hF.of_norm t
  have hnorm (j : ℤ) : ‖fourierCoeff f j • fourier j t‖ = ‖fourierCoeff f j‖ := by
    rw [norm_smul,fourier_apply,Circle.norm_coe,mul_one]
  have hsum : Summable (fun j : ℤ => ‖fourierCoeff f j • fourier j t‖) := hF.congr (fun j => (hnorm j).symm)
  have heq : ‖f t‖ = |r x| := by
    change ‖(r (axialCirclePoint t y) : ℂ)‖ = _
    rw [hx,Complex.norm_real,Real.norm_eq_abs]
  rw [← heq,← hh.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum
    (fun j => (hnorm j).trans_le (hcoeff y j)) hs)

/-- A first moment of actual slice coefficient bounds controls both
the coefficient supremum and its physical axial momentum. -/
theorem pointwise_budgets_of_axialSlice_firstMoment (r : Cell → ℝ)
    (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (w : ℤ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hs : Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j))
    (hcoeff : ∀ y j, ‖axialSliceFourierCoeff r y j‖ ≤ w j) :
    (∀ x : Cell, |r x| ≤ ∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ∧
      (∀ x : Cell, ‖scalarMomentum 0 (fun y => (r y : ℂ)) x‖ ≤
        (2*Real.pi)*(∑' j : ℤ, (1+(j.natAbs : ℝ))*w j)) := by
  let M (j : ℤ) := (1+(j.natAbs : ℝ))*w j
  have hBase (j : ℤ) : w j ≤ M j :=
    le_mul_of_one_le_left (hw j) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hrc : Continuous r := Complex.continuous_re.comp hr.continuous
  have hd : Continuous (realCoordinateDeriv 0 r) := by
    have h := (hr.coordinateDerivative 0).continuous
    rw [coordinateDeriv_ofReal r hr] at h
    exact Complex.continuous_re.comp h
  refine ⟨abs_profile_le_of_slice_coeff r hrc M hs
    (fun y j => (hcoeff y j).trans (hBase j)),fun x => ?_⟩
  have hcoeffD (y : TransverseCell) (j : ℤ) :
      ‖axialSliceFourierCoeff (realCoordinateDeriv 0 r) y j‖ ≤ (2*Real.pi)*M j := by
    rw [axialSliceFourierCoeff_realCoordinateDeriv r hr,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
      ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (hcoeff y j) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hw j))
  rw [scalarMomentum,coordinateDeriv_ofReal r hr,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,← tsum_mul_left]
  exact abs_profile_le_of_slice_coeff _ hd _ (hs.mul_left (2*Real.pi)) hcoeffD x

end PeriodicAcoustic.Class36
