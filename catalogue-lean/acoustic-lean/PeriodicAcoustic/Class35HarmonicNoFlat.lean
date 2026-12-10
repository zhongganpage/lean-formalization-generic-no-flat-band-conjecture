import PeriodicAcoustic.Class35FirstHarmonic
import PeriodicAcoustic.Class35ShearHarmonic
import PeriodicAcoustic.Class35AxialCover

/-! The single-harmonic result on arbitrary marked axial periods. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class35

open Class43
attribute [local instance] circleHaarMeasureSpace

/-- Pulling a first harmonic back through the degree-`m` axial cover gives
exactly the order-`m` profile, with its original transverse envelope. -/
theorem firstHarmonicProfile_comp_axialCoverCell (m : ℕ)
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) :
    firstHarmonicProfile a β ∘ axialCoverCell m = axialHarmonicProfile (m : ℤ) a β := by
  funext x
  have hy : transversePoint (axialCoverCell m x) = transversePoint x := by
    funext j
    fin_cases j <;> rfl
  change a (transversePoint (axialCoverCell m x)) +
      2 * (β (transversePoint (axialCoverCell m x)) * fourier 1 (m • x 0)).re =
    a (transversePoint x) + 2 * (β (transversePoint x) * fourier (m : ℤ) (x 0)).re
  have hχ : fourier 1 (m • x 0) = fourier (m : ℤ) (x 0) := by
    rw [fourier_apply, fourier_apply, one_zsmul, natCast_zsmul]
  rw [hy, hχ]

private theorem scaled_firstHarmonicProfile (a : TransverseCell → ℝ) (β : TransverseCell → ℂ)
    (t : ℝ) :
    firstHarmonicProfile (fun y => t * a y) (fun y => (t : ℂ) * β y) =
      fun x => t * firstHarmonicProfile a β x := by
  funext x
  unfold firstHarmonicProfile
  rw [mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- A single axial harmonic of any positive integer order has no flat
energy whenever the transverse block supplies an omitting phase. -/
theorem stationaryAxialHarmonic_noFlatOn_of_transverse_omission (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) (I : Set ℝ) (homit : ∀ E ∈ I, ∃ b, ¬ TransversePresent G b E) :
    NoFlatOn (stationaryField (axialHarmonicProfile (m : ℤ) a β) G c) I := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  let t : ℝ := (m : ℝ)^2
  have ht : 0 < t := pow_pos hmr 2
  have hβ' : Continuous (fun y => (t : ℂ) * β y) := continuous_const.mul hβ
  have hcontrast' (y : TransverseCell) : 2 * ‖(t : ℂ) * β y‖ < t * a y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_left_comm]
    exact mul_lt_mul_of_pos_left (hcontrast y) ht
  have hshort := stationaryFirstHarmonic_noFlatOn_of_transverse_omission (fun y => t * a y)
    (continuous_const.mul ha) (fun y => (t : ℂ) * β y) hβ' hcontrast' G hG hGsym hGpos
    (fun j => (m : ℝ) * c j) I homit
  rw [scaled_firstHarmonicProfile a β t] at hshort
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE hf
  have he := flat_iff_axialCover m hm (firstHarmonicProfile a β) G c
    (firstHarmonicProfile_continuous ha hβ) (firstHarmonicProfile_pos a β hcontrast) hG hGpos E
  rw [firstHarmonicProfile_comp_axialCoverCell m a β] at he
  exact (noFlatOn_iff_not_flat _ _).mp hshort E hE (he.mp hf)

/-- The same result for the original stationary tensor with an exact
periodic component in its transverse slope. -/
theorem closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (I : Set ℝ) (homit : ∀ E ∈ I, ∃ b, ¬ TransversePresent G b E) :
    NoFlatOn (closedSlopeField (axialHarmonicProfile (m : ℤ) a β) G c ψ) I := by
  rw [closedSlopeField_noFlatOn_iff _ G c hp hψ, transportedAxialProfile_axialHarmonicProfile hp]
  have hcψ : Continuous ψ := torusProjection_quotient.continuous_iff.mpr hψ.continuous
  exact stationaryAxialHarmonic_noFlatOn_of_transverse_omission m hm a ha _ 
    (transportedHarmonicCoefficient_continuous (m : ℤ) hcψ hβ)
    (fun y => by simpa only [transportedHarmonicCoefficient_norm] using hcontrast y)
    G hG hGsym hGpos c I homit

/-- With a constant positive definite transverse block the closed-slope
single-harmonic class has no flat energy at any positive harmonic order. -/
theorem closedSlopeAxialHarmonic_noFlatOn_constantTransverse (m : ℕ) (hm : 0 < m)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (M : Fin 2 → Fin 2 → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hMpos : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, M i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
    NoFlatOn (closedSlopeField (axialHarmonicProfile (m : ℤ) a β) (fun _ => M) c ψ) univ :=
  closedSlopeAxialHarmonic_noFlatOn_of_transverse_omission m hm a ha β hβ hcontrast (fun _ => M)
    (fun _ _ => continuous_const) (fun _ => hMsym) (fun _ => hMpos) c hp hψ univ
    (fun E _ => constantTransverse_exists_omission_of_posDef M hMsym hMpos E)

/-- The literal winding profiles with constant positive transverse block
give unconditional all-energy examples at arbitrary axial contrast. -/
theorem windingProfile_noFlatOn_constantTransverse (a₁ : TransverseCell → ℝ)
    (ha₁ : Continuous a₁) (ha₁pos : ∀ y, 0 < a₁ y) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (N : ℤ) (M : Fin 2 → Fin 2 → ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hMpos : ∀ z : Fin 2 → ℝ, z ≠ 0 → 0 < ∑ i, ∑ j, M i j * (z i * z j)) (c : Fin 2 → ℝ) :
    NoFlatOn (stationaryField (windingProfile a₁ r N) (fun _ => M) c) univ := by
  rw [windingProfile_eq_firstHarmonicProfile]
  refine stationaryFirstHarmonic_noFlatOn_constantTransverse (fun y => (1+r^2) * a₁ y)
    (continuous_const.mul ha₁) _ (windingCoefficient_continuous ha₁ r N) ?_ M hMsym hMpos c
  intro y
  have hm := windingProfile_margin a₁ hr₀ N y (ha₁pos y).le
  have hpos := mul_pos (pow_pos (sub_pos.mpr hr₁) 2) (ha₁pos y)
  linarith only [hm, hpos]

end PeriodicAcoustic.Class35
