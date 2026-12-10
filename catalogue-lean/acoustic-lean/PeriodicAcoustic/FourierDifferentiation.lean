import PeriodicAcoustic.WeakFibre
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Fourier differentiation for continuous functions with continuous directional derivatives on the unit torus. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- Translation a real distance along one coordinate of the torus. -/
def coordinateShift (j : Fin 3) (t : ℝ) : Cell := Pi.single j (t : UnitAddCircle)

@[simp] theorem coordinateShift_zero (j : Fin 3) : coordinateShift j 0 = 0 := by
  simp [coordinateShift]

theorem mFourier_eval_add (n : Index) (x y : Cell) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

theorem mFourier_coordinateShift (n : Index) (j : Fin 3) (t : ℝ) :
    mFourier n (coordinateShift j t) = Complex.exp (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I * t) := by
  simp only [mFourier, ContinuousMap.coe_mk, coordinateShift]
  rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, fourier_eval_zero])
    (fun hj => (hj (Finset.mem_univ j)).elim), Pi.single_eq_same, fourier_coe_apply]
  push_cast
  simp only [div_one]
  congr 1
  ring

theorem wave_translation_deriv (n : Index) (j : Fin 3) (x : Cell) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mFourier n (x + coordinateShift j s))
      (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I * mFourier n (x + coordinateShift j t)) t := by
  simp_rw [mFourier_eval_add, mFourier_coordinateShift]
  have hbase : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
  simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    ((hbase.const_mul (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I)).cexp.const_mul (mFourier n x))

/-- Taking an ordinary coordinate derivative multiplies the Fourier coefficient
by `2π i nⱼ`. The proof differentiates the integral of a translated function,
which is constant by Haar invariance. -/
theorem mFourierCoeff_coordinateDeriv (f g : Cell → ℂ) (j : Fin 3)
    (hf : Continuous f) (hg : Continuous g)
    (hderiv : ∀ x t, HasDerivAt (fun s : ℝ => f (x + coordinateShift j s))
      (g (x + coordinateShift j t)) t) (n : Index) :
    mFourierCoeff g n = (((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I) * mFourierCoeff f n := by
  let ω := ((2 * Real.pi * n j : ℝ) : ℂ) * Complex.I
  let F (t : ℝ) (x : Cell) := mFourier (-n) (x + coordinateShift j t) * f (x + coordinateShift j t)
  let G : Cell → ℂ := fun x => mFourier (-n) x * (g x - ω * f x)
  have hGc : Continuous G := (mFourier (-n)).continuous.mul (hg.sub (continuous_const.mul hf))
  obtain ⟨M, hM⟩ := (isCompact_range hGc.norm).bddAbove
  let F' (t : ℝ) (x : Cell) := G (x + coordinateShift j t)
  have hF (t : ℝ) : Continuous (F t) :=
    ((mFourier (-n)).continuous.mul hf).comp (continuous_id.add continuous_const)
  have hF' (t : ℝ) (x : Cell) : HasDerivAt (F · x) (F' t x) t := by
    have hw : (((2 * Real.pi * (-n) j : ℝ) : ℂ) * Complex.I) = -ω := by
      simp only [ω, Pi.neg_apply, Int.cast_neg, mul_neg, Complex.ofReal_neg, neg_mul]
    have h := (wave_translation_deriv (-n) j x t).mul (hderiv x t)
    change HasDerivAt (F · x) _ t at h
    rw [hw] at h
    convert h using 1
    simp only [F', G]
    ring
  have hI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure Cell)) (F := F) (F' := F') (x₀ := (0 : ℝ))
    (s := univ) (bound := fun _ => M) univ_mem
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hGc.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun x t _ => hM (mem_range_self (x + coordinateShift j t)))
    (integrable_const M) (Eventually.of_forall fun x t _ => hF' t x)).2
  have hconst : (fun t => ∫ x, F t x) = fun _ => ∫ x, mFourier (-n) x * f x := by
    funext t
    exact integral_add_right_eq_self (fun x : Cell => mFourier (-n) x * f x) (coordinateShift j t)
  rw [hconst] at hI
  have h0 := hI.unique (hasDerivAt_const (0 : ℝ) (∫ x : Cell, mFourier (-n) x * f x))
  have hi (f : Cell → ℂ) (hf : Continuous f) : Integrable (fun x => mFourier (-n) x * f x) :=
    ((mFourier (-n)).continuous.mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg0 : (∫ x, G x) = 0 := by simpa only [F', coordinateShift_zero, add_zero] using h0
  unfold G at hg0
  simp_rw [mul_sub, mul_left_comm (mFourier (-n) _) ω] at hg0
  rw [integral_sub (hi g hg) ((hi f hf).const_mul ω), integral_const_mul] at hg0
  exact sub_eq_zero.mp hg0

end PeriodicAcoustic
