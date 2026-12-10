import PeriodicAcoustic.Class37AxialLagEnvelope
import PeriodicAcoustic.Class31OpticalFourier
import PeriodicAcoustic.Class39OpticalFamily

/-! Real Fourier approximation in a finite axial derivative norm. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic

open Class31 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private def finiteFourierPartial (f : Cell → ℂ) (S : Finset Index) : C(Cell, ℂ) :=
  ∑ n ∈ S, mFourierCoeff f n • mFourier n

private theorem finiteFourierPartial_apply (f : Cell → ℂ) (S : Finset Index) (x : Cell) :
    finiteFourierPartial f S x = ∑ n ∈ S, mFourierCoeff f n*mFourier n x := by
  simp only [finiteFourierPartial,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

private theorem smooth_fourierPartial (f : Cell → ℂ) (S : Finset Index) :
    SmoothPeriodicScalar (finiteFourierPartial f S) := by
  have h (n : Index) : SmoothPeriodicScalar (mFourier n) := by
    change ContDiff ℝ ∞ (fun x : Phase => mFourier n (torusProjection x))
    simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
    apply contDiff_prod
    intro j _
    exact Complex.contDiff_exp.comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j))).div_const _)
  change ContDiff ℝ ∞ (fun y : Phase => finiteFourierPartial f S (torusProjection y))
  simp only [finiteFourierPartial_apply]
  exact ContDiff.sum fun n _ => contDiff_const.mul (h n)

private theorem coordinateDeriv_fourierPartial {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (S : Finset Index) :
    coordinateDeriv 0 (finiteFourierPartial f S) = finiteFourierPartial (coordinateDeriv 0 f) S := by
  funext x
  change deriv (fun t : ℝ => finiteFourierPartial f S (x+coordinateShift 0 t)) 0 = _
  simp only [finiteFourierPartial_apply]
  have h := HasDerivAt.fun_sum (u := S) fun n _ =>
    (wave_translation_deriv n 0 x 0).const_mul (mFourierCoeff f n)
  rw [h.deriv]
  simp only [coordinateShift_zero,add_zero]
  apply Finset.sum_congr rfl
  intro n _
  rw [hf.fourier_coordinateDeriv 0 n]
  ring

private theorem smooth_iterate_axialDerivative {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (j : ℕ) :
    SmoothPeriodicScalar ((coordinateDeriv 0)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.coordinateDerivative 0

private theorem iterate_coordinateDeriv_fourierPartial {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (S : Finset Index) (j : ℕ) :
    (coordinateDeriv 0)^[j] (finiteFourierPartial f S : Cell → ℂ) =
      finiteFourierPartial ((coordinateDeriv 0)^[j] f) S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,coordinateDeriv_fourierPartial (smooth_iterate_axialDerivative hf j),
      Function.iterate_succ_apply']

private theorem fourierPartial_re_finiteRealFourier (f : Cell → ℂ) (S : Finset Index) :
    FiniteRealFourier (fun x => (finiteFourierPartial f S x).re) := by
  classical
  have h (n : Index) : FiniteRealFourier (fun x => (mFourierCoeff f n*mFourier n x).re) := by
    simpa only [Complex.mul_re] using
      (((FiniteRealFourier.const (mFourierCoeff f n).re).mul (FiniteRealFourier.cosMode n)).sub
        ((FiniteRealFourier.const (mFourierCoeff f n).im).mul (FiniteRealFourier.sinMode n)))
  simp only [finiteFourierPartial_apply,Complex.re_sum]
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FiniteRealFourier.const 0
  | insert n S hn ih =>
    simpa only [Finset.sum_insert hn] using (h n).add ih

private theorem iterate_realDerivative_re_sub {f g : Cell → ℂ}
    (hf : SmoothPeriodicScalar f) (hg : SmoothPeriodicScalar g) (j : ℕ) :
    (realCoordinateDeriv 0)^[j] (fun x => (f x-g x).re) =
      fun x => (((coordinateDeriv 0)^[j] f) x-((coordinateDeriv 0)^[j] g) x).re := by
  induction j generalizing f g with
  | zero => rfl
  | succ j ih =>
    have he : realCoordinateDeriv 0 (fun x => (f x-g x).re) =
        fun x => (coordinateDeriv 0 f x-coordinateDeriv 0 g x).re := by
      funext x
      have hh := (hf.hasDerivAt_translate x 0 0).sub (hg.hasDerivAt_translate x 0 0)
      rw [coordinateShift_zero,add_zero] at hh
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh).deriv
    rw [Function.iterate_succ_apply,he,ih (hf.coordinateDerivative 0) (hg.coordinateDerivative 0),
      Function.iterate_succ_apply,Function.iterate_succ_apply]

/-- Every smooth real periodic coefficient admits one finite real
Fourier approximant for all axial derivatives through the specified
order, with the given uniform error bound. -/
theorem exists_finiteRealFourier_axialApproximation (u : Cell → ℝ)
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Cell → ℝ, FiniteRealFourier p ∧ SmoothPeriodicScalar (fun x => (p x : ℂ)) ∧
      AxialDerivativesBounded K ε (p-u) := by
  let f : Cell → ℂ := fun x => (u x : ℂ)
  let D (j : ℕ) := (coordinateDeriv 0)^[j] f
  let F (j : ℕ) : C(Cell, ℂ) := ⟨D j,(smooth_iterate_axialDerivative hu j).continuous⟩
  have hConv (j : ℕ) : Tendsto (finiteFourierPartial (D j)) atTop (nhds (F j)) := by
    have hs := ((smooth_iterate_axialDerivative hu j).summable_fourierCoeff_of_lattice 4
      (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm
    exact hasSum_mFourier_series_of_summable (f := F j) hs
  have hClose : ∀ᶠ S : Finset Index in atTop, ∀ j ∈ Finset.range (K+1),
      ‖finiteFourierPartial (D j) S-F j‖ < ε := by
    apply (eventually_all_finset (Finset.range (K+1))).mpr
    intro j _
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (hConv j) ε hε)
  obtain ⟨S,hS⟩ := hClose.exists
  let P := finiteFourierPartial f S
  let p : Cell → ℝ := fun x => (P x).re
  have hP := smooth_fourierPartial f S
  have hp : SmoothPeriodicScalar (fun x => (p x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hP)
  refine ⟨p,fourierPartial_re_finiteRealFourier f S,hp,?_⟩
  have hsub : p-u = fun x => (P x-f x).re := by
    funext x
    simp only [p,f,Pi.sub_apply,Complex.sub_re,Complex.ofReal_re]
  intro j hj x
  rw [hsub,iterate_realDerivative_re_sub hP hu,
    iterate_coordinateDeriv_fourierPartial hu S j]
  change |(finiteFourierPartial (D j) S x-F j x).re| ≤ ε
  exact ((Complex.abs_re_le_norm _).trans
    ((finiteFourierPartial (D j) S-F j).norm_coe_le_norm x)).trans
      (hS j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).le

end PeriodicAcoustic

