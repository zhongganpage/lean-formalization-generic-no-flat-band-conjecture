import PeriodicAcoustic.Class45OriginalCoordinateTransport
import PeriodicAcoustic.Class45LiteralExample
import PeriodicAcoustic.Class41LayeredExampleProfiles
import PeriodicAcoustic.Class43FastAxialBounds

/-! Exact sample identities and smooth positive data for the literal
two-rate Fourier tensor from Class 45. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class45

open Class37 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace
local instance literalProfilesCircleHaar : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs AddCircle.haarAddCircle.IsAddHaarMeasure

/-- The slow axial reference of the literal Class 45 tensor. -/
def literalExampleReferenceAxial (t : UnitAddCircle) : ℝ := 3+(fourier 2 t).re

/-- The reference with one slow and one independently sampled coordinate. -/
def literalExampleReferenceLayer (z : TransverseCell) : ℝ :=
  2+(1/4)*(fourier 1 (z 0)).re+(1/2)*(fourier 1 (z 1)).re

/-- The exact five-torus perturbation of the literal tensor. -/
def literalExampleFastProfile (y : TransverseFastCell) : ℝ :=
  (1/2)*(fourier 1 (y (Sum.inr 2))).im *
    (fourier 1 (y (Sum.inr 0)+y (Sum.inl 0))).re *
    (1+(1/5)*(fourier 1 (y (Sum.inl 1))).re)

private theorem fourier_unit_lift (n : ℤ) (z : ℝ) :
    fourier (T := 1) n (z : UnitAddCircle) =
      Complex.exp (((2*Real.pi*(n:ℝ)*z : ℝ):ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  simp
  ring

private theorem fourier_unit_re_lift (n : ℤ) (z : ℝ) :
    (fourier n (z : UnitAddCircle)).re = Real.cos (2*Real.pi*(n:ℝ)*z) := by
  rw [fourier_unit_lift,Complex.exp_ofReal_mul_I_re]

private theorem fourier_unit_im_lift (n : ℤ) (z : ℝ) :
    (fourier n (z : UnitAddCircle)).im = Real.sin (2*Real.pi*(n:ℝ)*z) := by
  rw [fourier_unit_lift,Complex.exp_ofReal_mul_I_im]

private theorem fourier_re_ge_neg_one (n : ℤ) (z : UnitAddCircle) :
    -(1:ℝ) ≤ (fourier n z).re := by
  have h := Complex.abs_re_le_norm (fourier n z : ℂ)
  have hh : |(fourier n z).re| ≤ 1 := by simpa only [fourier_apply,Circle.norm_coe] using h
  exact (abs_le.mp hh).1

theorem literalExampleReferenceAxial_smooth :
    ContDiff ℝ ∞ (fun z : ℝ => literalExampleReferenceAxial (z : UnitAddCircle)) := by
  simp only [literalExampleReferenceAxial,fourier_unit_re_lift]
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem literalExampleReferenceAxial_pos (t : UnitAddCircle) : 0 < literalExampleReferenceAxial t := by
  unfold literalExampleReferenceAxial
  linarith only [fourier_re_ge_neg_one 2 t]

theorem literalExampleReferenceLayer_smooth :
    ContDiff ℝ ∞ (literalExampleReferenceLayer ∘ transverseTorusProjection) := by
  simp only [Function.comp_def,literalExampleReferenceLayer,transverseTorusProjection,fourier_unit_re_lift]
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun y : TransversePhase => Real.cos (2*Real.pi*(1:ℤ)*y i)) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))
  exact (contDiff_const.add (contDiff_const.mul (hc 0))).add (contDiff_const.mul (hc 1))

theorem literalExampleReferenceLayer_pos (z : TransverseCell) : 0 < literalExampleReferenceLayer z := by
  unfold literalExampleReferenceLayer
  linarith only [fourier_re_ge_neg_one 1 (z 0),fourier_re_ge_neg_one 1 (z 1)]

private theorem literalExampleFastProfile_lift (y : (Fin 2 ⊕ Fin 3) → ℝ) :
    literalExampleFastProfile (transverseFastProjection y) =
      (1/2)*Real.sin (2*Real.pi*y (Sum.inr 2)) *
        Real.cos (2*Real.pi*(y (Sum.inr 0)+y (Sum.inl 0))) *
        (1+(1/5)*Real.cos (2*Real.pi*y (Sum.inl 1))) := by
  simp only [literalExampleFastProfile,transverseFastProjection,← AddCircle.coe_add,
    fourier_unit_im_lift,fourier_unit_re_lift,Int.cast_one,mul_one]

theorem literalExampleFastProfile_smooth :
    ContDiff ℝ ∞ (literalExampleFastProfile ∘ transverseFastProjection) := by
  simp only [Function.comp_def]
  simp_rw [literalExampleFastProfile_lift]
  have hCoord (i : Fin 2 ⊕ Fin 3) : ContDiff ℝ ∞ (fun y : (Fin 2 ⊕ Fin 3) → ℝ => y i) :=
    contDiff_apply ℝ ℝ i
  have hs : ContDiff ℝ ∞ (fun y : (Fin 2 ⊕ Fin 3) → ℝ => Real.sin (2*Real.pi*y (Sum.inr 2))) :=
    Real.contDiff_sin.comp (contDiff_const.mul (hCoord (Sum.inr 2)))
  have hc : ContDiff ℝ ∞ (fun y : (Fin 2 ⊕ Fin 3) → ℝ => Real.cos (2*Real.pi*y (Sum.inl 1))) :=
    Real.contDiff_cos.comp (contDiff_const.mul (hCoord (Sum.inl 1)))
  have hsum : ContDiff ℝ ∞ (fun y : (Fin 2 ⊕ Fin 3) → ℝ =>
      Real.cos (2*Real.pi*(y (Sum.inr 0)+y (Sum.inl 0)))) :=
    Real.contDiff_cos.comp (contDiff_const.mul
      ((hCoord (Sum.inr 0)).add (hCoord (Sum.inl 0))))
  exact ((contDiff_const.mul hs).mul hsum).mul (contDiff_const.add (contDiff_const.mul hc))

theorem literalExampleFastProfile_fastMean (x : Cell) (v : UnitAddCircle) :
    (∫ u : UnitAddCircle, literalExampleFastProfile (transverseFastPoint x ![u,v])) = 0 := by
  have hZero : (∫ u : UnitAddCircle, fourier (T := 1) 1 u) = 0 := by
    change (∫ u, (fourier (T := 1) 1 u : ℂ) ∂AddCircle.haarAddCircle) = 0
    have h := congrFun (fourierCoeff_fourier (T := 1) 1) 0
    simpa only [fourierCoeff,neg_zero,fourier_zero,ContinuousMap.one_apply,one_smul,
      Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1)] using h
  have hf : Integrable (fun u : UnitAddCircle => fourier (T := 1) 1 u) :=
    (fourier 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRe : (∫ u : UnitAddCircle, (fourier 1 u).re) =
      (∫ u : UnitAddCircle, fourier (T := 1) 1 u).re := integral_re hf
  let C := (1/2)*(fourier 1 (x 2)).im*(1+(1/5)*(fourier 1 v).re)
  have h (u : UnitAddCircle) : literalExampleFastProfile (transverseFastPoint x ![u,v]) =
      C*(fourier 1 (u+x 0)).re := by
    change (1/2)*(fourier 1 (x 2)).im*(fourier 1 (x 0+u)).re*(1+(1/5)*(fourier 1 v).re) = _
    rw [add_comm (x 0) u]
    dsimp only [C]
    ring
  simp_rw [h]
  rw [integral_const_mul,integral_add_right_eq_self (μ := volume)
    (fun u : UnitAddCircle => (fourier 1 u).re) (x 0),hRe,hZero,Complex.zero_re,mul_zero]

private theorem fourier_add_point (n : ℤ) (u v : UnitAddCircle) :
    (fourier n (u+v):ℂ) = fourier n u*fourier n v := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

private theorem fourier_one_zsmul (k : ℤ) (z : UnitAddCircle) :
    (fourier 1 (k • z):ℂ) = fourier k z := by
  rw [fourier_apply,fourier_apply,one_zsmul]

private theorem fourier_one_nsmul (N : ℕ) (z : UnitAddCircle) :
    (fourier 1 (N • z):ℂ) = fourier (N:ℤ) z := by
  rw [← natCast_zsmul,fourier_one_zsmul]

/-- The symbolic profiles sample to the documented finite Fourier coefficient. -/
theorem literalExampleAxial_eq (N M : ℕ) (k : ℤ) :
    tiltedCompensatedAxialProfile literalExampleReferenceAxial literalExampleReferenceLayer
      literalExampleFastProfile N M k 0 = exampleAxialProfile N M k := by
  funext x
  have hAx : (mFourier (![2,0,0] : Index) x : ℂ) = fourier 2 (x 0) := by
    simp [mFourier,Fin.prod_univ_three]
  have hLast (u : ℤ) : (mFourier (![0,0,u] : Index) x : ℂ) = fourier u (x 2) := by
    simp [mFourier,Fin.prod_univ_three]
  have hMix : (mFourier (![1,(N:ℤ),k] : Index) x:ℂ) =
      fourier 1 (x 0+(N • x 1+k • x 2)) := by
    rw [fourier_add_point,fourier_add_point,fourier_one_nsmul,fourier_one_zsmul]
    simp [mFourier,Fin.prod_univ_three,mul_assoc]
  unfold exampleAxialProfile
  rw [hAx,hLast,hLast,hMix]
  change (3+(fourier 2 (x 0)).re)*
      (2+(1/4)*(fourier 1 (x 2)).re+(1/2)*(fourier 1 (M • x 2)).re) +
    (1/2)*(fourier 1 (x 2)).im*(fourier 1 (x 0+(N • x 1+k • x 2))).re *
      (1+(1/5)*(fourier 1 (M • x 2)).re) + 0 = _
  rw [fourier_one_nsmul,add_zero]

/-- The literal matrix is exactly the constant-tilt field in the main theorem. -/
theorem literalExampleField_eq (c : ℝ) (N M : ℕ) (k : ℤ) :
    tiltedLayeredField
      (tiltedCompensatedAxialProfile literalExampleReferenceAxial literalExampleReferenceLayer
        literalExampleFastProfile N M k 0) layeredExampleConductivityX (fun _ => 1) c =
      exampleField c N M k := by
  rw [literalExampleAxial_eq]
  have h0 (p : Fin 2) : horizontalLift 0 p 0 = 0 := rfl
  have h1 (p : Fin 2) : horizontalLift 0 p 1 = (if 0 = p then 1 else 0) := rfl
  have h2 (p : Fin 2) : horizontalLift 0 p 2 = (if 1 = p then 1 else 0) := rfl
  funext x i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleField,tiltedLayeredField,stationaryField,layeredTransverseMatrix,transversePoint,
      layeredExampleConductivityX,mFourier,Fin.prod_univ_three,h0,h1,h2]
  all_goals ring

end PeriodicAcoustic.Class45
