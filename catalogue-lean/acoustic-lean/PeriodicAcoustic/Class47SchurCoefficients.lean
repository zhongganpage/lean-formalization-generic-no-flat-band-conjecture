import PeriodicAcoustic.Class43CrossingRank
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact quadratic and cubic Schur coefficients for a quadratic weak
pencil at a reducing crossing. -/

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private theorem hasDerivAt_compCLM
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {f : ℝ → Y →L[ℂ] Z} {g : ℝ → X →L[ℂ] Y}
    {f' : Y →L[ℂ] Z} {g' : X →L[ℂ] Y} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t => (f t).comp (g t)) (f'.comp (g s) + (f s).comp g') s := by
  let B := (ContinuousLinearMap.compL ℂ X Y Z).bilinearRestrictScalars ℝ
  have h := B.hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hg)
  change HasDerivAt (fun t => (f t).comp (g t)) ((f s).comp g' + f'.comp (g s)) s at h
  rwa [add_comm] at h

private theorem hasDerivAt_affine {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (a b : Z) : HasDerivAt (fun s : ℝ => a + s • b) b 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).smul_const b)
  change HasDerivAt (fun s : ℝ => a + s • b) (0 + (1:ℝ) • b) 0 at h
  simpa only [one_smul, zero_add] using h

private theorem hasDerivAt_quadratic (D₀ D₁ D₂ : Y →L[ℂ] Y) :
    HasDerivAt (fun s : ℝ => D₀ + s • D₁ + s^2 • D₂) D₁ 0 := by
  have h := (hasDerivAt_affine D₀ D₁).add (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const D₂)
  norm_num [Pi.add_apply, Pi.pow_apply, id] at h
  exact h

variable [CompleteSpace Y]

private theorem hasDerivAt_quadraticInverse
    (D₀ D₁ D₂ : Y →L[ℂ] Y) (hD : IsUnit D₀) :
    let R := Ring.inverse D₀
    HasDerivAt (fun s : ℝ => Ring.inverse (D₀ + s • D₁ + s^2 • D₂))
      (-(R.comp (D₁.comp R))) 0 := by
  obtain ⟨u, rfl⟩ := hD
  dsimp only
  let D (s : ℝ) := (u : Y →L[ℂ] Y) + s • D₁ + s^2 • D₂
  have hD₀ : D 0 = u := by simp [D]
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [← hD₀] at hi
  have h := hi.comp_hasDerivAt (0 : ℝ) (hasDerivAt_quadratic (u : Y →L[ℂ] Y) D₁ D₂)
  rw [Ring.inverse_unit]
  simpa only [Function.comp_def, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h

/-- The Schur correction is exactly `s²` times a normalized operator.
The normalized operator's value and derivative give the quadratic and
cubic terms, with the inverse on the full complementary space. -/
theorem quadraticSchurCorrection_normalized
    (B₁ B₂ : Y →L[ℂ] X) (C₁ C₂ : X →L[ℂ] Y)
    (D₀ D₁ D₂ : Y →L[ℂ] Y) (hD : IsUnit D₀) :
    let R := Ring.inverse D₀
    let H (s : ℝ) := (B₁ + s • B₂).comp
      ((Ring.inverse (D₀ + s • D₁ + s^2 • D₂)).comp (C₁ + s • C₂))
    (∀ s : ℝ, (s • B₁ + s^2 • B₂).comp
      ((Ring.inverse (D₀ + s • D₁ + s^2 • D₂)).comp (s • C₁ + s^2 • C₂)) = s^2 • H s) ∧
    H 0 = B₁.comp (R.comp C₁) ∧
    HasDerivAt H (B₂.comp (R.comp C₁) + B₁.comp (R.comp C₂) -
      B₁.comp ((R.comp (D₁.comp R)).comp C₁)) 0 := by
  dsimp only
  refine ⟨fun s => ?_, ?_, ?_⟩
  · have hB : s • B₁ + s^2 • B₂ = s • (B₁ + s • B₂) := by
      rw [smul_add, smul_smul, pow_two]
    have hC : s • C₁ + s^2 • C₂ = s • (C₁ + s • C₂) := by
      rw [smul_add, smul_smul, pow_two]
    rw [hB, hC, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, smul_smul, pow_two]
  · simp only [zero_smul, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  · have hi := hasDerivAt_quadraticInverse D₀ D₁ D₂ hD
    have hh := hasDerivAt_compCLM (hasDerivAt_affine B₁ B₂)
      (hasDerivAt_compCLM hi (hasDerivAt_affine C₁ C₂))
    simp only [zero_smul, add_zero, zero_pow (by decide : (2:ℕ) ≠ 0),
      ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg] at hh
    convert hh using 1
    · funext s
      simp only [ContinuousLinearMap.comp_add]
    · abel

/-- The exact Schur operator of a reducing quadratic pencil has the
Class 47 coefficients with an operator-norm remainder `o(s³)`. -/
theorem quadraticSchur_expansion
    (A₀ A₁ A₂ : X →L[ℂ] X) (B₁ B₂ : Y →L[ℂ] X) (C₁ C₂ : X →L[ℂ] Y)
    (D₀ D₁ D₂ : Y →L[ℂ] Y) (hD : IsUnit D₀) :
    let R := Ring.inverse D₀
    let S (s : ℝ) := A₀ + s • A₁ + s^2 • A₂ -
      (s • B₁ + s^2 • B₂).comp
        ((Ring.inverse (D₀ + s • D₁ + s^2 • D₂)).comp (s • C₁ + s^2 • C₂))
    let S₂ := A₂ - B₁.comp (R.comp C₁)
    let S₃ := B₁.comp ((R.comp (D₁.comp R)).comp C₁) -
      (B₂.comp (R.comp C₁) + B₁.comp (R.comp C₂))
    (fun s => S s - (A₀ + s • A₁ + s^2 • S₂ + s^3 • S₃)) =o[𝓝 0]
      (fun s : ℝ => s^3) := by
  dsimp only
  obtain ⟨hB, _, hder⟩ := quadraticSchurCorrection_normalized B₁ B₂ C₁ C₂ D₀ D₁ D₂ hD
  have ho := hder.isLittleO
  simp only [sub_zero, zero_smul, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ho
  have h := (isBigO_refl (fun s : ℝ => s^2) (𝓝 0)).smul_isLittleO ho
  refine h.neg_left.congr (fun s => ?_) (fun s => ?_)
  · rw [hB s]
    simp only [smul_sub, smul_add, smul_smul, ← pow_succ]
    abel
  · simp only [smul_eq_mul, ← pow_succ]

end PeriodicAcoustic.Class47
