import PeriodicAcoustic.R030TorusConnection
import PeriodicAcoustic.WeakFibre
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Fourier differentiation of smooth sections on the literal two-torus. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.Remark030

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

abbrev MagneticCell := UnitAddTorus (Fin 2)

/-- Translation a real distance along one coordinate of the torus. -/
def magneticCoordinateShift (j : Fin 2) (t : ℝ) : MagneticCell := Pi.single j (t : UnitAddCircle)

@[simp] theorem magneticCoordinateShift_zero (j : Fin 2) : magneticCoordinateShift j 0 = 0 := by
  simp [magneticCoordinateShift]

theorem magneticFourier_eval_add (n : (Fin 2 → ℤ)) (x y : MagneticCell) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem magneticFourier_coordinateShift (n : (Fin 2 → ℤ)) (j : Fin 2) (t : ℝ) :
    mFourier n (magneticCoordinateShift j t) = Complex.exp (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I * t) := by
  simp only [mFourier, ContinuousMap.coe_mk, magneticCoordinateShift]
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, fourier_eval_zero])
    (fun hj => (hj (Finset.mem_univ j)).elim), Pi.single_eq_same, fourier_coe_apply]
  push_cast
  simp only [div_one]
  congr 1
  ring

theorem magneticWaveTranslationDerivative (n : (Fin 2 → ℤ)) (j : Fin 2) (x : MagneticCell) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mFourier n (x + magneticCoordinateShift j s))
      (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I * mFourier n (x + magneticCoordinateShift j t)) t := by
  simp_rw [magneticFourier_eval_add, magneticFourier_coordinateShift]
  have hbase : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    ((hbase.const_mul (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I)).cexp.const_mul (mFourier n x))

/-- Taking an ordinary coordinate derivative multiplies the Fourier coefficient
by `2π i nⱼ`. The proof differentiates the integral of a translated function,
which is constant by Haar invariance. -/
theorem magneticFourierCoeff_coordinateDeriv (f g : MagneticCell → ℂ) (j : Fin 2)
    (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x t, HasDerivAt (fun s : ℝ => f (x + magneticCoordinateShift j s))
      (g (x + magneticCoordinateShift j t)) t) (n : (Fin 2 → ℤ)) :
    mFourierCoeff g n = (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) * mFourierCoeff f n := by
  let ω := ((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I
  let F (t : ℝ) (x : MagneticCell) := mFourier (-n) (x + magneticCoordinateShift j t) * f (x + magneticCoordinateShift j t)
  let G : MagneticCell → ℂ := fun x => mFourier (-n) x * (g x - ω * f x)
  have hGc : Continuous G := (mFourier (-n)).continuous.mul (hg.sub (continuous_const.mul hf))
  obtain ⟨M, hM⟩ := (isCompact_range hGc.norm).bddAbove
  let F' (t : ℝ) (x : MagneticCell) := G (x + magneticCoordinateShift j t)
  have hF (t : ℝ) : Continuous (F t) :=
    ((mFourier (-n)).continuous.mul hf).comp (continuous_id.add continuous_const)
  have hF' (t : ℝ) (x : MagneticCell) : HasDerivAt (F · x) (F' t x) t := by
    have hw : (((2 * Real.pi * (-n) j : ℝ) : ℂ) * Complex.I) = -ω := by
      simp only [ω, Pi.neg_apply, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul]
    have h := (magneticWaveTranslationDerivative (-n) j x t).mul (hderiv x t)
    change HasDerivAt (F · x) _ t at h
    rw [hw] at h
    convert h using 1
    simp only [F', G]
    ring
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure MagneticCell)) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := univ) (bound := fun _ => M) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hGc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ => hM (mem_range_self (x + magneticCoordinateShift j t)))
    (integrable_const M) (Eventually.of_forall fun x t _ => hF' t x)).2
  have hconst : (fun t => ∫ x, F t x) = fun _ => ∫ x, mFourier (-n) x * f x := by
    funext t
    exact integral_add_right_eq_self (fun x : MagneticCell => mFourier (-n) x * f x) (magneticCoordinateShift j t)
  rw [hconst] at hI
  have h0 := hI.unique (hasDerivAt_const (0 : ℝ) (∫ x : MagneticCell, mFourier (-n) x * f x))
  have hi (f : MagneticCell → ℂ) (hf : Continuous f) : Integrable (fun x => mFourier (-n) x * f x) :=
    ((mFourier (-n)).continuous.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg0 : (∫ x, G x) = 0 := by simpa only [F', magneticCoordinateShift_zero, add_zero] using h0
  unfold G at hg0
  simp_rw [mul_sub, mul_left_comm (mFourier (-n) _) ω] at hg0
  rw [integral_sub (hi g hg) ((hi f hf).const_mul ω), integral_const_mul] at hg0
  exact sub_eq_zero.mp hg0


open private coordinateAxis coordinateDerivative_eq_fderiv
  from PeriodicAcoustic.R030PeriodicConnection

def magneticCellProjection (p : Position) : MagneticCell :=
  ![(p.1 : UnitAddCircle), (p.2 : UnitAddCircle)]

private theorem magneticCellProjection_surjective : Function.Surjective magneticCellProjection := by
  intro x
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (x 1)
  refine ⟨(a,b), funext fun i => ?_⟩
  fin_cases i <;> first | exact ha | exact hb

def magneticScalarCell (f : Position → ℂ) (hf : Continuous f)
    (hper : LatticePeriodic f) : C(MagneticCell,ℂ) :=
  (magneticDescend f hf hper).comp
    ⟨fun z => (z 0,z 1), (continuous_apply _).prodMk (continuous_apply _)⟩

@[simp]
theorem magneticScalarCell_projection (f : Position → ℂ) (hf : Continuous f)
    (hper : LatticePeriodic f) (p : Position) :
    magneticScalarCell f hf hper (magneticCellProjection p) = f p := by
  change magneticDescend f hf hper (magneticProjection p) = f p
  exact magneticDescend_projection f hf hper p

private theorem magneticCellProjection_translate (p : Position) (j : Fin 2) (s : ℝ) :
    magneticCellProjection (p + s • coordinateAxis j) =
      magneticCellProjection p + magneticCoordinateShift j s := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [magneticCellProjection, coordinateAxis, magneticCoordinateShift]

theorem magneticScalarCell_fourier_derivative (f : Position → ℂ) (hf : ContDiff ℝ ⊤ f)
    (hper : LatticePeriodic f) (j : Fin 2) (n : Fin 2 → ℤ) :
    mFourierCoeff (magneticScalarCell (coordinateDerivative j f)
      (coordinateDerivative_smooth j hf).continuous
      (coordinateDerivative_latticePeriodic j hper)) n =
    (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) *
      mFourierCoeff (magneticScalarCell f hf.continuous hper) n := by
  apply magneticFourierCoeff_coordinateDeriv _ _ j
    (magneticScalarCell f hf.continuous hper).continuous
    (magneticScalarCell (coordinateDerivative j f) (coordinateDerivative_smooth j hf).continuous
      (coordinateDerivative_latticePeriodic j hper)).continuous
  intro x t
  obtain ⟨p,rfl⟩ := magneticCellProjection_surjective x
  simp_rw [← magneticCellProjection_translate, magneticScalarCell_projection]
  rw [coordinateDerivative_eq_fderiv j _ (hf.differentiable (by simp) _)]
  have hLine := ((hasDerivAt_id t).smul_const (coordinateAxis j)).const_add p
  have h := (hf.differentiable (by simp) (p + t • coordinateAxis j)).hasFDerivAt.comp_hasDerivAt t hLine
  simpa only [id_eq, one_smul, Function.comp_def] using h

end PeriodicAcoustic.Remark030
