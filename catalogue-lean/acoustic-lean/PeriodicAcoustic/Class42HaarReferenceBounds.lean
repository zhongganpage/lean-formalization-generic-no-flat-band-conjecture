import PeriodicAcoustic.Class39RepetitionProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! The physical transverse Haar reference retains the original floor
and axial derivative bounds. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance haarReferenceCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem haarReference_axialIterate_smooth {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (n : ℕ) :
    SmoothPeriodicScalar (fun x => ((realCoordinateDeriv 0)^[n] α x : ℂ)) := by
  induction n with
  | zero => exact hα
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact coordinateDeriv_ofReal _ ih 0 ▸ ih.coordinateDerivative 0

/-- All ordinary derivatives of the normalized transverse Haar average
are the same averages of the physical axial derivatives. -/
theorem iteratedDeriv_transverseHaarReference (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (n : ℕ) :
    iteratedDeriv n (transverseHaarReference α) =
      transverseHaarReference ((realCoordinateDeriv 0)^[n] α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    exact funext fun t =>
      (transverseHaarReference_hasDerivAt _ (haarReference_axialIterate_smooth hα n) t).deriv

/-- Each ordinary axial derivative of the Haar reference has the
original uniform cap, with no loss at any finite order. -/
theorem abs_iteratedDeriv_transverseHaarReference_le {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {N : ℕ} {B : ℝ}
    (hBudget : AxialDerivativesBounded N B α) {n : ℕ} (hn : n ≤ N) (t : ℝ) :
    |iteratedDeriv n (transverseHaarReference α) t| ≤ B := by
  rw [iteratedDeriv_transverseHaarReference α hα n,transverseHaarReference]
  have hPoint (y : TransverseCell) :
      ‖(realCoordinateDeriv 0)^[n] α (axialCirclePoint (t : UnitAddCircle) y)‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact hBudget n hn _
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure TransverseCell))
      (Eventually.of_forall hPoint)

/-- Averaging keeps the lower bound and the zeroth-order upper cap. -/
theorem transverseHaarReference_bounds {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α) (t : ℝ) :
    a ≤ transverseHaarReference α t ∧ transverseHaarReference α t ≤ B := by
  refine ⟨transverseHaarReference_lower α (Complex.continuous_re.comp hα.continuous) hFloor t,?_⟩
  have h := abs_iteratedDeriv_transverseHaarReference_le hα hBudget (Nat.zero_le N) t
  exact (le_abs_self _).trans (by simpa only [iteratedDeriv_zero] using h)

private theorem deriv_periodic_one {f : ℝ → ℝ} (hper : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro t
  rw [← deriv_comp_add_const]
  congr 1
  exact funext hper

private theorem realCoordinateDeriv_zero_axialProfile (f : ℝ → ℝ)
    (hper : Function.Periodic f 1) :
    realCoordinateDeriv 0 (axialProfile f) = axialProfile (deriv f) := by
  funext x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [axialProfile_lift _ (deriv_periodic_one hper)]
  unfold realCoordinateDeriv
  have he : (fun t : ℝ => axialProfile f (torusProjection y + coordinateShift 0 t)) =
      fun t : ℝ => f (t+y 0) := by
    funext t
    rw [← torusProjection_translate,axialProfile_lift f hper]
    simp [coordinateUnit,add_comm]
  rw [he,deriv_comp_add_const,zero_add]

private theorem iterate_realCoordinateDeriv_zero_axialProfile (f : ℝ → ℝ)
    (hper : Function.Periodic f 1) (n : ℕ) :
    (realCoordinateDeriv 0)^[n] (axialProfile f) = axialProfile (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,realCoordinateDeriv_zero_axialProfile f hper,
      ih _ (deriv_periodic_one hper),iteratedDeriv_succ']

/-- The axial profile of the physical Haar reference satisfies the same
real axial derivative budget as the original coefficient. -/
theorem axialDerivativesBounded_transverseHaarReference {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {N : ℕ} {B : ℝ}
    (hBudget : AxialDerivativesBounded N B α) :
    AxialDerivativesBounded N B (axialProfile (transverseHaarReference α)) := by
  intro n hn x
  rw [iterate_realCoordinateDeriv_zero_axialProfile _ (transverseHaarReference_periodic α) n]
  unfold axialProfile
  exact abs_iteratedDeriv_transverseHaarReference_le hα hBudget hn _

/-- The optical length stays between the lengths for the two constant
coefficients set by the floor and cap. -/
theorem transverseHaarReference_opticalLength_bounds {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α) :
    Real.sqrt (1/B) ≤ opticalLength (transverseHaarReference α) (fun _ => 1) ∧
      opticalLength (transverseHaarReference α) (fun _ => 1) ≤ Real.sqrt (1/a) := by
  let r := transverseHaarReference α
  have hr (t : ℝ) : a ≤ r t ∧ r t ≤ B := transverseHaarReference_bounds hα hFloor hBudget t
  have hPos (t : ℝ) : 0 < r t := ha.trans_le (hr t).1
  let g (t : ℝ) := Real.sqrt (1/r t)
  have hg : Continuous g :=
    (continuous_const.div (transverseHaarReference_smooth α hα).continuous
      (fun t => (hPos t).ne')).sqrt
  have hlo (t : ℝ) : Real.sqrt (1/B) ≤ g t :=
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le (hPos t) (hr t).2)
  have hhi (t : ℝ) : g t ≤ Real.sqrt (1/a) :=
    Real.sqrt_le_sqrt (one_div_le_one_div_of_le ha (hr t).1)
  have hLow := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    (intervalIntegrable_const (c := Real.sqrt (1/B))) (hg.intervalIntegrable _ _) (fun t _ => hlo t)
  have hHigh := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0:ℝ) ≤ 1)
    (hg.intervalIntegrable _ _) (intervalIntegrable_const (c := Real.sqrt (1/a))) (fun t _ => hhi t)
  exact ⟨by simpa [opticalLength,g,r] using hLow,by simpa [opticalLength,g,r] using hHigh⟩

/-- The constant axial stiffness associated with the Haar reference stays
in the original ellipticity interval. -/
theorem transverseHaarReference_opticalStrength_bounds {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α) :
    let ℓ := opticalLength (transverseHaarReference α) (fun _ => 1)
    a ≤ 1/ℓ^2 ∧ 1/ℓ^2 ≤ B := by
  let ℓ := opticalLength (transverseHaarReference α) (fun _ => 1)
  have hB : 0 < B := ha.trans_le ((transverseHaarReference_bounds hα hFloor hBudget 0).1.trans
    (transverseHaarReference_bounds hα hFloor hBudget 0).2)
  have hlo : Real.sqrt (1/B) ≤ ℓ := (transverseHaarReference_opticalLength_bounds hα ha hFloor hBudget).1
  have hhi : ℓ ≤ Real.sqrt (1/a) := (transverseHaarReference_opticalLength_bounds hα ha hFloor hBudget).2
  have hPos : 0 < ℓ := (Real.sqrt_pos.mpr (one_div_pos.mpr hB)).trans_le hlo
  have hLoSq : 1/B ≤ ℓ^2 := by
    simpa only [Real.sq_sqrt (one_div_nonneg.mpr hB.le)] using
      (sq_le_sq₀ (Real.sqrt_nonneg _) hPos.le).mpr hlo
  have hHiSq : ℓ^2 ≤ 1/a := by
    simpa only [Real.sq_sqrt (one_div_nonneg.mpr ha.le)] using
      (sq_le_sq₀ hPos.le (Real.sqrt_nonneg _)).mpr hhi
  exact ⟨by simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (sq_pos_of_pos hPos) hHiSq,
    by simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr hB) hLoSq⟩

end PeriodicAcoustic.Class42
