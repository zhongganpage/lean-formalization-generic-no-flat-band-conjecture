import PeriodicAcoustic.Class44RowFourierBlock
import PeriodicAcoustic.SmoothPeriodicScalar
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness and uniform vertical derivative bounds for the exact
Fourier block multiplier. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

/-- A smooth real lift on the transverse circles gives a smooth
periodic symbol on the physical cell. -/
theorem rowTransverseSymbol_smooth (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : ContDiff ℝ ∞ (fun y : ℝ × ℝ => e ((y.1 : UnitAddCircle), (y.2 : UnitAddCircle)))) :
    SmoothPeriodicScalar (rowTransverseSymbol e) :=
  he.comp ((contDiff_apply ℝ ℝ (1 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (2 : Fin 3)))

private theorem row_section_continuous :
    Continuous (fun p : UnitAddCircle × UnitAddCircle => (![0,p.1,p.2] : Cell)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

private theorem rowIterate_vertical_smooth {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (k : ℕ) : SmoothPeriodicScalar ((coordinateDeriv 2)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.coordinateDerivative 2

private def rowVerticalLevel (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (k : ℕ) :
    C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ⟨fun p => ((coordinateDeriv 2)^[k] (rowTransverseSymbol e)) ![0,p.1,p.2],
    (rowIterate_vertical_smooth he k).continuous.comp row_section_continuous⟩

private theorem rowVerticalLevel_zero (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) :
    rowVerticalLevel e he 0 = e := by
  ext p
  rfl

private theorem rowVerticalLevel_derivative (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (k : ℕ) (X : UnitAddCircle) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowVerticalLevel e he k (X, (s : UnitAddCircle)))
      (rowVerticalLevel e he (k+1) (X, (t : UnitAddCircle))) t := by
  let x : Cell := ![0,X,0]
  have hshift (s : ℝ) : x + coordinateShift 2 s = ![0,X,(s : UnitAddCircle)] := by
    funext i
    fin_cases i <;> simp [x, coordinateShift]
  simpa only [hshift, rowVerticalLevel, ContinuousMap.coe_mk, Function.iterate_succ_apply'] using
    (rowIterate_vertical_smooth he k).hasDerivAt_translate x 2 t

private theorem rowVerticalFourier_derivative (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (h : ℤ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rowFourierCoefficient (rowVerticalLevel e he k) h (s : UnitAddCircle))
      (rowFourierCoefficient (rowVerticalLevel e he (k+1)) h (t : UnitAddCircle)) t := by
  let E := rowVerticalLevel e he k
  let D := rowVerticalLevel e he (k+1)
  let g (z : UnitAddCircle) : C(UnitAddCircle, ℂ) :=
    ⟨fun X => E (X,z), E.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let p (z : UnitAddCircle) : C(UnitAddCircle, ℂ) :=
    ⟨fun X => D (X,z), D.continuous.comp (continuous_id.prodMk continuous_const)⟩
  change HasDerivAt (fun s : ℝ => fourierCoeff (g (s : UnitAddCircle)) h)
    (fourierCoeff (p (t : UnitAddCircle)) h) t
  exact hasDerivAt_firstRowCoefficient g p (fun t X => rowVerticalLevel_derivative e he k X t)
    ‖D‖ (fun z X => D.norm_coe_le_norm (X,z)) h t

/-- Extracting a fixed first-coordinate Fourier coefficient preserves
smoothness of the lifted last-coordinate multiplier. -/
theorem rowLastSymbol_fourierCoefficient_smooth (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (h : ℤ) :
    SmoothPeriodicScalar (rowLastSymbol (rowFourierCoefficient e h)) := by
  let c (k : ℕ) (t : ℝ) := rowFourierCoefficient (rowVerticalLevel e he k) h (t : UnitAddCircle)
  have hD (k : ℕ) (t : ℝ) : HasDerivAt (c k) (c (k+1) t) t :=
    rowVerticalFourier_derivative e he h k t
  have hC (n : ℕ) (k : ℕ) : ContDiff ℝ n (c k) := by
    induction n generalizing k with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact (rowFourierCoefficient (rowVerticalLevel e he k) h).continuous.comp
        (AddCircle.continuous_mk' 1)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hD k t).differentiableAt, by simp, ?_⟩
      have hd : deriv (c k) = c (k+1) := funext fun t => (hD k t).deriv
      rw [hd]
      exact ih (k+1)
  have hs : ContDiff ℝ ∞ (c 0) := contDiff_infty.mpr (fun n => hC n 0)
  have hc : c 0 = fun t : ℝ => rowFourierCoefficient e h (t : UnitAddCircle) := by
    simp only [c, rowVerticalLevel_zero]
  rw [hc] at hs
  exact hs.comp (contDiff_apply ℝ ℝ (2 : Fin 3))

private theorem coordinateDeriv_rowLastSymbol (v w : C(UnitAddCircle, ℂ))
    (h : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v (s : UnitAddCircle)) (w (t : UnitAddCircle)) t) :
    coordinateDeriv 2 (rowLastSymbol v) = rowLastSymbol w := by
  funext x
  obtain ⟨t,_,ht⟩ := AddCircle.eq_coe_Ico (x 2)
  have hs (s : ℝ) : rowLastSymbol v (x + coordinateShift 2 s) =
      v ((t+s : ℝ) : UnitAddCircle) := by
    change v ((x + coordinateShift 2 s) 2) = _
    simp [coordinateShift, ht]
  have hShift : HasDerivAt (fun s : ℝ => t+s) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add t
  have hd := ((h t).scomp_of_eq (0 : ℝ) hShift (by simp)).deriv
  change deriv (fun s : ℝ => v ((t+s : ℝ) : UnitAddCircle)) 0 = (1 : ℝ) • w (t : UnitAddCircle) at hd
  rw [one_smul, ht] at hd
  simp_rw [coordinateDeriv, hs]
  exact hd

private theorem rowLastSymbol_fourierCoefficient_iterate (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (h : ℤ) (k : ℕ) :
    (coordinateDeriv 2)^[k] (rowLastSymbol (rowFourierCoefficient e h)) =
      rowLastSymbol (rowFourierCoefficient (rowVerticalLevel e he k) h) := by
  induction k with
  | zero => simp only [Function.iterate_zero, id_eq, rowVerticalLevel_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    exact coordinateDeriv_rowLastSymbol _ _ (rowVerticalFourier_derivative e he h k)

/-- An individual vertical derivative of the extracted symbol is
bounded by the same uniform bound on that derivative before extraction. -/
theorem rowLastSymbol_fourierCoefficient_vertical_bound (e : C(UnitAddCircle × UnitAddCircle, ℂ))
    (he : SmoothPeriodicScalar (rowTransverseSymbol e)) (h : ℤ) (k : ℕ) (B : ℝ)
    (hB : ∀ x, ‖((coordinateDeriv 2)^[k] (rowTransverseSymbol e)) x‖ ≤ B)
    (x : Cell) :
    ‖((coordinateDeriv 2)^[k] (rowLastSymbol (rowFourierCoefficient e h))) x‖ ≤ B := by
  rw [rowLastSymbol_fourierCoefficient_iterate e he h k]
  change ‖rowFourierCoefficient (rowVerticalLevel e he k) h (x 2)‖ ≤ B
  rw [rowFourierCoefficient_apply, fourierCoeff]
  have hb (X : UnitAddCircle) :
      ‖fourier (-h) X • rowVerticalLevel e he k (X,x 2)‖ ≤ B := by
    simp only [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    exact hB _
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle)) (Eventually.of_forall hb)

end PeriodicAcoustic.Class44

