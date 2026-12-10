import PeriodicAcoustic.Class41FastAxialBounds
import PeriodicAcoustic.Class41LayeredExamplePeriod
import PeriodicAcoustic.Class37LayeredWeakTransport
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! The literal Class 41 tensor has the separated positive reference and
the jointly smooth, mean-zero fast profile of the general construction. -/

noncomputable section

open Function MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

def layeredExampleReferenceAxial (t : ℝ) : ℝ :=
  3 + Real.cos (4 * Real.pi * t)

def layeredExampleReferenceLayer (z : UnitAddCircle) : ℝ :=
  2 + (1 / 4) * (fourier 1 z).re

def layeredExampleConductivityX (z : UnitAddCircle) : ℝ :=
  2 + (fourier 1 z).re

def layeredExampleFastProfile (y : UnitAddTorus (Fin 4)) : ℝ :=
  (fourier 1 (y 3)).im * (fourier 1 (y 0)).im * (fourier 1 (y 1)).re +
    (1 / 3) * (fourier 1 (y 3)).re * (fourier 1 (y 0 + y 1)).re

private theorem fourier_unit_lift (n : ℤ) (s : ℝ) :
    fourier (T := 1) n (s : UnitAddCircle) =
      Complex.exp (((2 * Real.pi * (n : ℝ) * s : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  simp
  ring

private theorem fourier_one_re_lift (s : ℝ) :
    (fourier 1 (s : UnitAddCircle)).re = Real.cos (2 * Real.pi * s) := by
  rw [fourier_unit_lift]
  simpa only [Int.cast_one, mul_one] using Complex.exp_ofReal_mul_I_re (2 * Real.pi * s)

private theorem fourier_one_im_lift (s : ℝ) :
    (fourier 1 (s : UnitAddCircle)).im = Real.sin (2 * Real.pi * s) := by
  rw [fourier_unit_lift]
  simpa only [Int.cast_one, mul_one] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * s)

theorem layeredExampleReferenceAxial_periodic : Periodic layeredExampleReferenceAxial 1 := by
  intro t
  unfold layeredExampleReferenceAxial
  rw [show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

theorem layeredExampleReferenceAxial_smooth : ContDiff ℝ ∞ layeredExampleReferenceAxial :=
  contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem layeredExampleReferenceAxial_pos (t : ℝ) : 0 < layeredExampleReferenceAxial t := by
  unfold layeredExampleReferenceAxial
  linarith only [Real.neg_one_le_cos (4 * Real.pi * t)]

theorem layeredExampleReferenceLayer_lift (z : ℝ) :
    layeredExampleReferenceLayer (z : UnitAddCircle) = 2 + (1 / 4) * Real.cos (2 * Real.pi * z) := by
  rw [layeredExampleReferenceLayer, fourier_one_re_lift]

theorem layeredExampleReferenceLayer_smooth :
    ContDiff ℝ ∞ (fun z : ℝ => layeredExampleReferenceLayer (z : UnitAddCircle)) := by
  simp_rw [layeredExampleReferenceLayer_lift]
  exact contDiff_const.add (contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

theorem layeredExampleReferenceLayer_floor (z : UnitAddCircle) : (7/4 : ℝ) ≤ layeredExampleReferenceLayer z := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [layeredExampleReferenceLayer_lift]
  linarith only [Real.neg_one_le_cos (2 * Real.pi * s)]

theorem layeredExampleReferenceLayer_pos (z : UnitAddCircle) : 0 < layeredExampleReferenceLayer z :=
  (show (0 : ℝ) < 7/4 by norm_num).trans_le (layeredExampleReferenceLayer_floor z)

theorem layeredExampleReferenceLayer_transverse :
    TransverseFunction (fun x : Cell => layeredExampleReferenceLayer (x 2)) := by
  intro x y h
  exact congrArg layeredExampleReferenceLayer (h 2 (by decide))

theorem layeredExampleReferenceLayer_smoothCell :
    SmoothPeriodicScalar (fun x : Cell => (layeredExampleReferenceLayer (x 2) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (layeredExampleReferenceLayer_smooth.comp (contDiff_apply ℝ ℝ 2))

theorem layeredExampleConductivityX_lift (z : ℝ) :
    layeredExampleConductivityX (z : UnitAddCircle) = 2 + Real.cos (2 * Real.pi * z) := by
  rw [layeredExampleConductivityX, fourier_one_re_lift]

theorem layeredExampleConductivityX_smooth :
    ContDiff ℝ ∞ (fun z : ℝ => layeredExampleConductivityX (z : UnitAddCircle)) := by
  simp_rw [layeredExampleConductivityX_lift]
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem layeredExampleConductivityX_floor (z : UnitAddCircle) : 1 ≤ layeredExampleConductivityX z := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [layeredExampleConductivityX_lift]
  linarith only [Real.neg_one_le_cos (2 * Real.pi * s)]

theorem layeredExampleConductivityX_pos (z : UnitAddCircle) : 0 < layeredExampleConductivityX z :=
  zero_lt_one.trans_le (layeredExampleConductivityX_floor z)

theorem layeredExampleConductivityX_continuous : Continuous layeredExampleConductivityX :=
  continuous_const.add (Complex.continuous_re.comp (fourier 1).continuous)

theorem layeredExampleFastProfile_lift (y : Fin 4 → ℝ) :
    layeredExampleFastProfile (fastTorusProjection y) =
      Real.sin (2 * Real.pi * y 3) * Real.sin (2 * Real.pi * y 0) * Real.cos (2 * Real.pi * y 1) +
        (1 / 3) * Real.cos (2 * Real.pi * y 3) * Real.cos (2 * Real.pi * (y 0 + y 1)) := by
  simp only [layeredExampleFastProfile, fastTorusProjection, ← AddCircle.coe_add,
    fourier_one_re_lift, fourier_one_im_lift]

theorem layeredExampleFastProfile_smooth :
    ContDiff ℝ ∞ (layeredExampleFastProfile ∘ fastTorusProjection) := by
  simp only [Function.comp_def]
  simp_rw [layeredExampleFastProfile_lift]
  have hs (i : Fin 4) :
      ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Real.sin (2 * Real.pi * y i)) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  have hc (i : Fin 4) :
      ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Real.cos (2 * Real.pi * y i)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  have hsum : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => Real.cos (2 * Real.pi * (y 0 + y 1))) :=
    Real.contDiff_cos.comp (contDiff_const.mul ((contDiff_apply ℝ ℝ 0).add (contDiff_apply ℝ ℝ 1)))
  exact (((hs 3).mul (hs 0)).mul (hc 1)).add ((contDiff_const.mul (hc 3)).mul hsum)

theorem layeredExampleFastProfile_continuous : Continuous layeredExampleFastProfile :=
  fastTorusProjection_quotient.continuous_iff.mpr layeredExampleFastProfile_smooth.continuous

private theorem fourier_one_integral_zero : (∫ u : UnitAddCircle, fourier (T := 1) 1 u) = 0 := by
  change (∫ u, (fourier (T := 1) 1 u : ℂ) ∂AddCircle.haarAddCircle) = 0
  have h := congrFun (fourierCoeff_fourier (T := 1) 1) 0
  simpa only [fourierCoeff, neg_zero, fourier_zero, ContinuousMap.one_apply, one_smul,
    Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1)] using h

theorem layeredExampleFastProfile_fastMean (x : Cell) :
    (∫ u : UnitAddCircle, layeredExampleFastProfile (fastCirclePoint x u)) = 0 := by
  have hf : Integrable (fun u : UnitAddCircle => fourier (T := 1) 1 u) := (fourier 1).continuous
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : (∫ u : UnitAddCircle, (fourier 1 u).im) = 0 := by
    rw [show (∫ u : UnitAddCircle, (fourier 1 u).im) =
      (∫ u : UnitAddCircle, fourier (T := 1) 1 u).im from integral_im hf,
      fourier_one_integral_zero, Complex.zero_im]
  have hr : (∫ u : UnitAddCircle, (fourier 1 (u + x 0)).re) = 0 := by
    rw [integral_add_right_eq_self (μ := volume) (fun u : UnitAddCircle => (fourier 1 u).re) (x 0),
      show (∫ u : UnitAddCircle, (fourier 1 u).re) =
        (∫ u : UnitAddCircle, fourier (T := 1) 1 u).re from integral_re hf,
      fourier_one_integral_zero, Complex.zero_re]
  let a := (fourier 1 (x 2)).im * (fourier 1 (x 0)).re
  let b := (1 / 3) * (fourier 1 (x 2)).re
  have he (u : UnitAddCircle) :
      layeredExampleFastProfile (fastCirclePoint x u) =
        a * (fourier 1 u).im + b * (fourier 1 (u + x 0)).re := by
    have h₁ : fastCirclePoint x u 1 = x 0 := rfl
    have h₃ : fastCirclePoint x u 3 = x 2 := rfl
    have h₀ : fastCirclePoint x u 0 = u := rfl
    rw [layeredExampleFastProfile, h₁, h₃, h₀]
    dsimp only [a, b]
    ring
  have hf' : Integrable (fun u : UnitAddCircle => fourier 1 (u + x 0)) :=
    ((fourier 1).continuous.comp (continuous_id.add continuous_const))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  have ha : Integrable (fun u : UnitAddCircle => a * (fourier 1 u).im) :=
    hf.im.const_mul a
  have hb : Integrable (fun u : UnitAddCircle => b * (fourier 1 (u + x 0)).re) :=
    hf'.re.const_mul b
  rw [integral_add ha hb, integral_const_mul, integral_const_mul, hi, hr,
    mul_zero, mul_zero, add_zero]

theorem layeredExampleFastProfile_axialBudget (k : ℕ) :
    ∃ B ≥ 0, (∀ u, AxialDerivativesBounded k B
      (fun x => layeredExampleFastProfile (fastCirclePoint x u))) ∧
      (∀ N : ℕ, AxialDerivativesBounded k B
        (fun x => layeredExampleFastProfile (fastCirclePoint x (N • x 1)))) :=
  exists_fastAxialDerivativesBounded layeredExampleFastProfile_smooth k

theorem layeredExampleAxialProfile_eq_winding (N : ℕ) (x : Cell) :
    layeredExampleAxialProfile N x = axialProfile layeredExampleReferenceAxial x *
      layeredExampleReferenceLayer (x 2) + layeredExampleFastProfile (fastCirclePoint x (N • x 1)) := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  let v : Fin 4 → ℝ := Fin.cases ((N : ℝ) * y 1) y
  have hv : fastCirclePoint (torusProjection y) (N • torusProjection y 1) = fastTorusProjection v := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change N • (y 1 : UnitAddCircle) = (((N : ℝ) * y 1 : ℝ) : UnitAddCircle)
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [layeredExampleAxialProfile_lift, axialProfile_lift _ layeredExampleReferenceAxial_periodic,
    hv, layeredExampleFastProfile_lift]
  change _ = layeredExampleReferenceAxial (y 0) * layeredExampleReferenceLayer (y 2 : UnitAddCircle) + _
  rw [layeredExampleReferenceLayer_lift, layeredExampleReferenceAxial]
  have h₁ : v 1 = y 0 := rfl
  have h₃ : v 3 = y 2 := rfl
  have h₀ : v 0 = (N : ℝ) * y 1 := rfl
  rw [h₁, h₃, h₀, add_comm ((N : ℝ) * y 1) (y 0)]
  ring

/-- The full axial coefficient has a derivative bound independent of the
winding degree. The reference is fixed and the winding only changes the
first transverse coordinate of the fast profile. -/
theorem layeredExampleAxialProfile_axialBudget (k : ℕ) :
    ∃ B ≥ 0, ∀ N, AxialDerivativesBounded k B (layeredExampleAxialProfile N) := by
  let r : Cell → ℝ := fun x =>
    axialProfile layeredExampleReferenceAxial x * layeredExampleReferenceLayer (x 2)
  have hAx : SmoothPeriodicScalar (fun x => (axialProfile layeredExampleReferenceAxial x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth _ layeredExampleReferenceAxial_periodic
      layeredExampleReferenceAxial_smooth)
  have hR : SmoothPeriodicScalar (fun x => (r x : ℂ)) := by
    simpa only [SmoothPeriodicScalar, r, Function.comp_def, Complex.ofReal_mul] using
      hAx.mul layeredExampleReferenceLayer_smoothCell
  obtain ⟨C, hC, hC₁⟩ := exists_axialDerivativesBounded_of_smooth hR k
  obtain ⟨D, hD, _, hD₁⟩ := layeredExampleFastProfile_axialBudget k
  refine ⟨C + D, add_nonneg hC hD, fun N => ?_⟩
  rw [show layeredExampleAxialProfile N =
    r + (fun x => layeredExampleFastProfile (fastCirclePoint x (N • x 1))) from
      funext (layeredExampleAxialProfile_eq_winding N)]
  exact hC₁.add (hD₁ N) hR (fastWinding_smooth layeredExampleFastProfile_smooth N)

theorem layeredExampleTransverseProfile_eq_conductivityX (x : Cell) :
    layeredExampleTransverseProfile x = layeredExampleConductivityX (x 2) := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  rw [layeredExampleTransverseProfile_lift]
  exact (layeredExampleConductivityX_lift (y 2)).symm

theorem layeredExampleSlowField_eq_stationaryField (N : ℕ) (ε : ℝ) :
    layeredExampleSlowField N ε = stationaryField
      (fun x => axialProfile layeredExampleReferenceAxial x * layeredExampleReferenceLayer (x 2) +
        layeredExampleFastProfile (fastCirclePoint x (N • x 1)) + layeredExampleSlowPerturbation ε x)
      (layeredTransverseMatrix layeredExampleConductivityX 0 (fun _ => 1)) 0 := by
  have hx : horizontalLift 0 0 = ![0, 1, 0] := by
    funext i
    fin_cases i <;> rfl
  have hz : horizontalLift 0 1 = ![0, 0, 1] := by
    funext i
    fin_cases i <;> rfl
  funext x i j
  fin_cases i <;> fin_cases j <;>
    simp [layeredExampleSlowField, stationaryField, layeredTransverseMatrix, transversePoint, hx, hz,
      layeredExampleAxialProfile_eq_winding, layeredExampleTransverseProfile_eq_conductivityX]

theorem layeredExampleField_eq_stationaryField (N : ℕ) :
    layeredExampleField N = stationaryField
      (fun x => axialProfile layeredExampleReferenceAxial x * layeredExampleReferenceLayer (x 2) +
        layeredExampleFastProfile (fastCirclePoint x (N • x 1)))
      (layeredTransverseMatrix layeredExampleConductivityX 0 (fun _ => 1)) 0 := by
  have he : layeredExampleSlowField N 0 = layeredExampleField N := by
    funext x i j
    simp [layeredExampleSlowField, layeredExampleField, layeredExampleSlowPerturbation]
  simpa only [he, layeredExampleSlowPerturbation, zero_mul, add_zero] using
    layeredExampleSlowField_eq_stationaryField N 0

end PeriodicAcoustic.Class41
