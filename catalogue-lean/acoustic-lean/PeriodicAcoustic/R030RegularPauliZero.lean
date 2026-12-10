import PeriodicAcoustic.R030PauliFrames
import PeriodicAcoustic.R030LiteralMagneticFourier
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.Determinant

/-! The unique positive regular zero of the literal Pauli line section. -/

noncomputable section

open scoped Matrix

namespace PeriodicAcoustic.Remark030

private theorem textureNormSq_smooth :
    ContDiff ℝ ⊤ (fun p : Position => textureNormSq p.1 p.2) := by
  simp_rw [textureNormSq_eq]
  fun_prop

theorem normalizedTexture_smooth (i : Fin 3) :
    ContDiff ℝ ⊤ (fun p : Position => normalizedTexture p.1 p.2 i) := by
  unfold normalizedTexture
  apply ContDiff.div
  · fin_cases i <;> simp [texture] <;> fun_prop
  · exact textureNormSq_smooth.sqrt fun p =>
      (zero_lt_one.trans_le (textureNormSq_one_le p.1 p.2)).ne'
  · exact fun p => (Real.sqrt_pos.2 (zero_lt_one.trans_le (textureNormSq_one_le p.1 p.2))).ne'

def southPreimage : Position := (1 / 2, 1 / 2)

def fundamentalSquare : Set Position := Set.Ico 0 1 ×ˢ Set.Ico 0 1

def northSection (p : Position) : Fin 2 → ℂ :=
  northPauliFrame (normalizedTexture p.1 p.2 0)
    (normalizedTexture p.1 p.2 1) (normalizedTexture p.1 p.2 2)

def southSection (p : Position) : Fin 2 → ℂ :=
  southPauliFrame (normalizedTexture p.1 p.2 0)
    (normalizedTexture p.1 p.2 1) (normalizedTexture p.1 p.2 2)

theorem project_northSection (p : Position) :
    (projector p.1 p.2).mulVec (northSection p) = northSection p :=
  sphereProjector_northPauliFrame (normalizedTexture_unit p.1 p.2)

theorem project_southSection (p : Position) :
    (projector p.1 p.2).mulVec (southSection p) = southSection p :=
  sphereProjector_southPauliFrame (normalizedTexture_unit p.1 p.2)

private theorem south_preimage_normalized :
    normalizedTexture southPreimage.1 southPreimage.2 0 = 0 ∧
      normalizedTexture southPreimage.1 southPreimage.2 1 = 0 ∧
      normalizedTexture southPreimage.1 southPreimage.2 2 = -1 :=
  (texture_southPole_unique (by norm_num [southPreimage]) (by norm_num [southPreimage])).mpr ⟨rfl,rfl⟩

theorem southSection_ne_zero_near_southPreimage :
    ∀ᶠ p in nhds southPreimage, southSection p ≠ 0 := by
  have hcont : ContinuousAt (fun p : Position => normalizedTexture p.1 p.2 2) southPreimage :=
    (normalizedTexture_smooth 2).continuous.continuousAt
  have he : ∀ᶠ p in nhds southPreimage, normalizedTexture p.1 p.2 2 < 1 :=
    hcont.eventually_lt continuousAt_const (by rw [south_preimage_normalized.2.2]; norm_num)
  exact he.mono fun _ hp => southPauliFrame_ne_zero hp

theorem northSection_zero_set_in_fundamentalSquare :
    {p ∈ fundamentalSquare | northSection p = 0} = {southPreimage} := by
  ext p
  constructor
  · intro hp
    have h0 := congrFun hp.2 (0 : Fin 2)
    have h1 := congrFun hp.2 (1 : Fin 2)
    change (1 : ℂ) + (normalizedTexture p.1 p.2 2 : ℂ) = 0 at h0
    change (normalizedTexture p.1 p.2 0 : ℂ) +
      Complex.I * (normalizedTexture p.1 p.2 1 : ℂ) = 0 at h1
    have hz2 : normalizedTexture p.1 p.2 2 = -1 := by
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hr
      linarith
    have hz0 := congrArg Complex.re h1
    have hz1 := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
      one_mul, sub_zero, add_zero, zero_add, Complex.zero_re, Complex.zero_im] at hz0 hz1
    have hpre := (texture_southPole_unique hp.1.1 hp.1.2).mp ⟨hz0,hz1,hz2⟩
    exact Set.mem_singleton_iff.mpr (Prod.ext hpre.1 hpre.2)
  · rintro (rfl : p = southPreimage)
    refine ⟨by norm_num [fundamentalSquare, southPreimage], ?_⟩
    ext i
    fin_cases i <;>
      simp [northSection, northPauliFrame, south_preimage_normalized.1,
        south_preimage_normalized.2.1, south_preimage_normalized.2.2]

private theorem northPauliFrame_eq_south_smul {a b c : ℝ} (h : a^2+b^2+c^2 = 1) (hc : c < 1) :
    northPauliFrame a b c =
      (((a : ℂ)+Complex.I*b)/(1-c)) • southPauliFrame a b c := by
  have hden : (1 : ℂ) - c ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) - c ≠ 0 by linarith)
  have htrans : (a : ℂ)^2 + (b : ℂ)^2 = 1 - (c : ℂ)^2 := by
    exact_mod_cast (show a^2+b^2 = 1-c^2 by linarith)
  have hp : ((a : ℂ)+Complex.I*b)*((a : ℂ)-Complex.I*b) = 1-(c : ℂ)^2 := by
    calc
      _ = (a : ℂ)^2-Complex.I^2*(b : ℂ)^2 := by ring
      _ = (a : ℂ)^2+(b : ℂ)^2 := by rw [Complex.I_sq]; ring
      _ = _ := htrans
  ext i
  fin_cases i
  · change (1 : ℂ)+c = (((a : ℂ)+Complex.I*b)/(1-c))*((a : ℂ)-Complex.I*b)
    rw [div_mul_eq_mul_div, hp, eq_div_iff hden]
    ring
  · change ((a : ℂ)+Complex.I*b) = (((a : ℂ)+Complex.I*b)/(1-c))*((1 : ℂ)-c)
    rw [div_mul_cancel₀ _ hden]

/-- Real coordinates for the coefficient of the north section in the south frame. -/
def southFrameCoefficient (p : Position) : Position :=
  (normalizedTexture p.1 p.2 0 / (1 - normalizedTexture p.1 p.2 2),
   normalizedTexture p.1 p.2 1 / (1 - normalizedTexture p.1 p.2 2))

theorem northSection_eq_southSection_smul (p : Position) (hp : normalizedTexture p.1 p.2 2 < 1) :
    northSection p = (((southFrameCoefficient p).1 : ℂ) +
      Complex.I * ((southFrameCoefficient p).2 : ℂ)) • southSection p := by
  unfold northSection southSection southFrameCoefficient
  rw [northPauliFrame_eq_south_smul (normalizedTexture_unit p.1 p.2) hp]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, add_div, mul_div_assoc]

private theorem half_turn : 2 * Real.pi * (1 / 2) = Real.pi := by ring

private theorem textureNormSq_southPreimage : textureNormSq southPreimage.1 southPreimage.2 = 1 := by
  change textureNormSq (1/2) (1/2) = 1
  rw [textureNormSq_eq, half_turn, Real.cos_pi]
  ring

private theorem southFrame_normalizedTextureFirst_derivative :
    HasFDerivAt (fun p : Position => normalizedTexture p.1 p.2 0)
      ((-2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) southPreimage := by
  have hcoord : HasFDerivAt (@Prod.fst ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) southPreimage :=
    hasFDerivAt_fst
  have hsin := (hcoord.const_smul (2 * Real.pi)).sin
  have hsqrt : DifferentiableAt ℝ (fun p : Position => Real.sqrt (textureNormSq p.1 p.2)) southPreimage :=
    (textureNormSq_smooth.differentiable (by simp) _).sqrt (by rw [textureNormSq_southPreimage]; norm_num)
  have hsval : Real.sqrt (textureNormSq southPreimage.1 southPreimage.2) = 1 := by
    rw [textureNormSq_southPreimage, Real.sqrt_one]
  have hsne : Real.sqrt (textureNormSq southPreimage.1 southPreimage.2) ≠ 0 := by
    rw [hsval]
    norm_num
  have hinv := (hasDerivAt_inv hsne).comp_hasFDerivAt southPreimage hsqrt.hasFDerivAt
  have h := hsin.mul hinv
  have hsinarg : (2 * Real.pi) • southPreimage.1 = Real.pi := half_turn
  have hfun : (fun p : Position => normalizedTexture p.1 p.2 0) =
      (fun x => Real.sin (((2 * Real.pi) • @Prod.fst ℝ ℝ) x)) *
        ((fun y => y⁻¹) ∘ fun p => Real.sqrt (textureNormSq p.1 p.2)) := by
    funext p
    simp only [normalizedTexture, texture, Matrix.cons_val_zero, Pi.mul_apply, Pi.smul_apply, Function.comp_apply]
    exact div_eq_mul_inv _ _
  rw [← hfun] at h
  simpa only [Pi.smul_apply, Function.comp_apply, hsinarg, hsval, Real.sin_pi, Real.cos_pi,
    inv_one, one_smul, zero_smul, zero_add, smul_smul, neg_one_mul, neg_mul, zero_mul, one_mul] using h

private theorem southFrame_normalizedTextureSecond_derivative :
    HasFDerivAt (fun p : Position => normalizedTexture p.1 p.2 1)
      ((-2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ) southPreimage := by
  have hcoord : HasFDerivAt (@Prod.snd ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) southPreimage :=
    hasFDerivAt_snd
  have hsin := (hcoord.const_smul (2 * Real.pi)).sin
  have hsqrt : DifferentiableAt ℝ (fun p : Position => Real.sqrt (textureNormSq p.1 p.2)) southPreimage :=
    (textureNormSq_smooth.differentiable (by simp) _).sqrt (by rw [textureNormSq_southPreimage]; norm_num)
  have hsval : Real.sqrt (textureNormSq southPreimage.1 southPreimage.2) = 1 := by
    rw [textureNormSq_southPreimage, Real.sqrt_one]
  have hsne : Real.sqrt (textureNormSq southPreimage.1 southPreimage.2) ≠ 0 := by
    rw [hsval]
    norm_num
  have hinv := (hasDerivAt_inv hsne).comp_hasFDerivAt southPreimage hsqrt.hasFDerivAt
  have h := hsin.mul hinv
  have hsinarg : (2 * Real.pi) • southPreimage.2 = Real.pi := half_turn
  have hfun : (fun p : Position => normalizedTexture p.1 p.2 1) =
      (fun x => Real.sin (((2 * Real.pi) • @Prod.snd ℝ ℝ) x)) *
        ((fun y => y⁻¹) ∘ fun p => Real.sqrt (textureNormSq p.1 p.2)) := by
    funext p
    simp only [normalizedTexture, texture, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply, Pi.smul_apply, Function.comp_apply]
    exact div_eq_mul_inv _ _
  rw [← hfun] at h
  simpa only [Pi.smul_apply, Function.comp_apply, hsinarg, hsval, Real.sin_pi, Real.cos_pi,
    inv_one, one_smul, zero_smul, zero_add, smul_smul, neg_one_mul, neg_mul, zero_mul, one_mul] using h

theorem southFrameCoefficient_hasFDerivAt :
    HasFDerivAt southFrameCoefficient
      ((-Real.pi) • ContinuousLinearMap.id ℝ Position) southPreimage := by
  let den (p : Position) := 1 - normalizedTexture p.1 p.2 2
  have hden : den southPreimage = 2 := by
    change 1 - normalizedTexture southPreimage.1 southPreimage.2 2 = 2
    rw [south_preimage_normalized.2.2]
    norm_num
  have hD : DifferentiableAt ℝ den southPreimage :=
    ((normalizedTexture_smooth 2).differentiable (by simp) _).const_sub 1
  have hn : den southPreimage ≠ 0 := by rw [hden]; norm_num
  have hinv := (hasDerivAt_inv hn).comp_hasFDerivAt southPreimage hD.hasFDerivAt
  have h₁ := southFrame_normalizedTextureFirst_derivative.mul hinv
  have h₂ := southFrame_normalizedTextureSecond_derivative.mul hinv
  have h := h₁.prodMk h₂
  have hfun : southFrameCoefficient = fun p =>
      ((((fun x : Position => normalizedTexture x.1 x.2 0) * ((fun y => y⁻¹) ∘ den)) p),
       (((fun x : Position => normalizedTexture x.1 x.2 1) * ((fun y => y⁻¹) ∘ den)) p)) := by
    funext p
    simp only [southFrameCoefficient, den, div_eq_mul_inv, Pi.mul_apply, Function.comp_apply]
  rw [← hfun] at h
  simp only [Function.comp_apply, south_preimage_normalized.1,
    south_preimage_normalized.2.1, hden, zero_smul, zero_add] at h
  have he : ((2 : ℝ)⁻¹ • ((-2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      ((2 : ℝ)⁻¹ • ((-2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
      (-Real.pi) • ContinuousLinearMap.id ℝ Position := by
    ext <;> simp
  rwa [he] at h

/-- The oriented local zero of the north section has positive Jacobian. -/
theorem southFrameCoefficient_determinant_pos :
    0 < LinearMap.det ((fderiv ℝ southFrameCoefficient southPreimage).toLinearMap) := by
  rw [southFrameCoefficient_hasFDerivAt.fderiv]
  change 0 < LinearMap.det ((-Real.pi) • (LinearMap.id : Position →ₗ[ℝ] Position))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_prod]
  simp
  positivity

private theorem sphereProjector_mulVec_frames (a b c : ℝ) (v : Fin 2 → ℂ) :
    (sphereProjector a b c).mulVec v =
      (v 0 / 2) • northPauliFrame a b c + (v 1 / 2) • southPauliFrame a b c := by
  funext i
  fin_cases i <;> simp [sphereProjector, pauli, northPauliFrame, southPauliFrame,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem sphereProjector_has_line_image {a b c : ℝ} (h : a^2+b^2+c^2 = 1) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      (sphereProjector a b c).mulVec v = v ↔ ∃ z : ℂ, v = z • w := by
  by_cases hc : c < 1
  · refine ⟨southPauliFrame a b c, southPauliFrame_ne_zero hc, fun v => ⟨?_, ?_⟩⟩
    · intro hv
      use (v 0 / 2) * (((a : ℂ)+Complex.I*b)/(1-c)) + v 1 / 2
      calc
        v = (sphereProjector a b c).mulVec v := hv.symm
        _ = _ := by
          rw [sphereProjector_mulVec_frames, northPauliFrame_eq_south_smul h hc]
          simp only [smul_smul, add_smul]
    · rintro ⟨z,rfl⟩
      rw [Matrix.mulVec_smul, sphereProjector_southPauliFrame h]
  · have hcn : -1 < c := by linarith [not_lt.mp hc]
    refine ⟨northPauliFrame a b c, northPauliFrame_ne_zero hcn, fun v => ⟨?_, ?_⟩⟩
    · intro hv
      use v 0 / 2 + (v 1 / 2) * (((a : ℂ)-Complex.I*b)/(1+c))
      calc
        v = (sphereProjector a b c).mulVec v := hv.symm
        _ = _ := by
          rw [sphereProjector_mulVec_frames, pauliFrame_transition h hcn]
          simp only [smul_smul, add_smul]
    · rintro ⟨z,rfl⟩
      rw [Matrix.mulVec_smul, sphereProjector_northPauliFrame h]

theorem projector_has_line_image (p : Position) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      (projector p.1 p.2).mulVec v = v ↔ ∃ z : ℂ, v = z • w :=
  sphereProjector_has_line_image (normalizedTexture_unit p.1 p.2)

end PeriodicAcoustic.Remark030
