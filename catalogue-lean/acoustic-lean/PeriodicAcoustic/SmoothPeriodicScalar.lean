import PeriodicAcoustic.FourierDifferentiation
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The smooth periodic lift and its descended coordinate derivatives. -/

noncomputable section

open MeasureTheory Topology
open scoped ContDiff

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Quotient map from real coordinates to the unit three-torus. -/
def torusProjection (y : Phase) : Cell := fun i => (y i : UnitAddCircle)

theorem torusProjection_quotient : IsQuotientMap torusProjection := by
  have h : ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap h).isQuotientMap

/-- Smoothness of a torus function means smoothness of its periodic pullback
to real coordinates. -/
def SmoothPeriodicScalar (f : Cell → ℂ) : Prop := ContDiff ℝ ∞ (f ∘ torusProjection)

theorem SmoothPeriodicScalar.continuous {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) :
    Continuous f := torusProjection_quotient.continuous_iff.mpr (ContDiff.continuous hf)

/-- Ordinary coordinate derivative, defined on the torus by the periodic
translation action. -/
def coordinateDeriv (j : Fin 3) (f : Cell → ℂ) (x : Cell) : ℂ :=
  deriv (fun t : ℝ => f (x + coordinateShift j t)) 0

def coordinateUnit (j : Fin 3) : Phase := Pi.single j 1

theorem torusProjection_translate (y : Phase) (j : Fin 3) (t : ℝ) :
    torusProjection (y + t • coordinateUnit j) = torusProjection y + coordinateShift j t := by
  ext i
  change (↑(y i + t * coordinateUnit j i) : UnitAddCircle) = (y i : UnitAddCircle) + _
  rw [AddCircle.coe_add]
  by_cases h : i = j
  · subst i
    simp [coordinateUnit, coordinateShift]
  · simp [coordinateUnit, coordinateShift, Pi.single_eq_of_ne h]

private theorem torusLine_hasDerivAt (y : Phase) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => y + s • coordinateUnit j) (coordinateUnit j) t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (coordinateUnit j)).const_add y

private theorem lift_coordinate_hasDerivAt {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (y : Phase) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (torusProjection y + coordinateShift j s))
      (fderiv ℝ (f ∘ torusProjection) (y + t • coordinateUnit j) (coordinateUnit j)) t := by
  have h := ((contDiff_infty_iff_fderiv.mp hf).1 (y + t • coordinateUnit j)).hasFDerivAt
    |>.comp_hasDerivAt t (torusLine_hasDerivAt y j t)
  change HasDerivAt (fun s => f (torusProjection (y + s • coordinateUnit j))) _ t at h
  simpa only [torusProjection_translate] using h

theorem coordinateDeriv_lift {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (y : Phase) (j : Fin 3) : coordinateDeriv j f (torusProjection y) =
      fderiv ℝ (f ∘ torusProjection) y (coordinateUnit j) := by
  simpa only [coordinateDeriv, zero_smul, add_zero] using (lift_coordinate_hasDerivAt hf y j 0).deriv

theorem SmoothPeriodicScalar.coordinateDerivative {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 3) : SmoothPeriodicScalar (coordinateDeriv j f) := by
  have heq : (coordinateDeriv j f ∘ torusProjection) =
      (fun y => fderiv ℝ (f ∘ torusProjection) y (coordinateUnit j)) := by
    funext y
    exact coordinateDeriv_lift hf y j
  unfold SmoothPeriodicScalar
  rw [heq]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem SmoothPeriodicScalar.hasDerivAt_translate {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (x : Cell) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + coordinateShift j s))
      (coordinateDeriv j f (x + coordinateShift j t)) t := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  rw [← torusProjection_translate, coordinateDeriv_lift hf]
  exact lift_coordinate_hasDerivAt hf y j t

theorem SmoothPeriodicScalar.fourier_coordinateDeriv {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (j : Fin 3) (n : Index) :
    UnitAddTorus.mFourierCoeff (coordinateDeriv j f) n =
      (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) * UnitAddTorus.mFourierCoeff f n :=
  mFourierCoeff_coordinateDeriv _ _ j hf.continuous (hf.coordinateDerivative j).continuous
    (fun x t => hf.hasDerivAt_translate x j t) n

end PeriodicAcoustic
