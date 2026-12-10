import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The transverse diagonal of the graph example has the sum of the
direct and reflected axial cosines. Its exact ratio of first axial
Fourier coefficients is the inverse of the graph phase. -/

open MeasureTheory AddCircle
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class97

noncomputable section

private theorem fourier_add_point (n : ℤ) (t s : UnitAddCircle) :
    fourier n (t + s) = fourier n t * fourier n s := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

private theorem fourier_neg_point (n : ℤ) (t : UnitAddCircle) :
    fourier n (-t) = fourier (-n) t := by
  simp only [fourier_apply, smul_neg, neg_smul]

theorem axial_negative_character_inv (x : UnitAddCircle) : fourier (-1) x = (fourier 1 x)⁻¹ := by
  have hm : fourier (-1) x * fourier 1 x = 1 := by rw [← fourier_add]; norm_num
  have h : fourier 1 x ≠ 0 := by
    intro hz
    simp [hz] at hm
  simpa only [one_div] using (eq_div_iff h).2 hm

/-- The circle representative for the unit-frequency cosine. -/
def graphAxialCosine (t : UnitAddCircle) : ℂ := (fourier 1 t + fourier (-1) t) / 2

theorem graphAxialCosine_coe (t : ℝ) :
    graphAxialCosine (t : UnitAddCircle) = (Real.cos (2 * Real.pi * t) : ℂ) := by
  rw [graphAxialCosine, fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos, Complex.cos]
  norm_num
  congr 1 <;> congr 1 <;> ring

/-- The literal transverse diagonal profile after freezing the transverse
coordinates. The common transverse scalar contains Q³ and both h factors. -/
def graphAxialDiagonalSlice (s : ℂ) (g t : UnitAddCircle) : ℂ :=
  s * ((3 + graphAxialCosine t) + (3 + graphAxialCosine (-t + g)))

theorem graphAxialDiagonalSlice_expansion (s : ℂ) (g t : UnitAddCircle) :
    graphAxialDiagonalSlice s g t = 6 * s * fourier 0 t +
      (s / 2 * (1 + (fourier 1 g)⁻¹)) * fourier 1 t +
      (s / 2 * (1 + fourier 1 g)) * fourier (-1) t := by
  simp only [graphAxialDiagonalSlice, graphAxialCosine, fourier_add_point,
    fourier_neg_point, neg_neg, axial_negative_character_inv g, fourier_zero]
  ring

local instance unitCircleFact : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem axial_threeCoefficients (c b d : ℂ) (n : ℤ) :
    fourierCoeff (fun t : UnitAddCircle => c * fourier 0 t + b * fourier 1 t + d * fourier (-1) t) n =
      c * Pi.single (M := fun _ : ℤ => ℂ) 0 1 n + b * Pi.single (M := fun _ : ℤ => ℂ) 1 1 n + d * Pi.single (M := fun _ : ℤ => ℂ) (-1) 1 n := by
  let f : UnitAddCircle → ℂ := fun t => c * fourier 0 t
  let g : UnitAddCircle → ℂ := fun t => b * fourier 1 t
  let h : UnitAddCircle → ℂ := fun t => d * fourier (-1) t
  have hf : Integrable f haarAddCircle :=
    (continuous_const.mul (fourier 0).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g haarAddCircle :=
    (continuous_const.mul (fourier 1).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : Integrable h haarAddCircle :=
    (continuous_const.mul (fourier (-1)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change fourierCoeff (f + g + h) n = _
  rw [fourierCoeff.add (hf.add hg) hh, fourierCoeff.add hf hg]
  simp only [Pi.add_apply, f, g, h, fourierCoeff.const_mul, fourierCoeff_fourier]

theorem graphAxialDiagonalSlice_coefficients (s : ℂ) (g : UnitAddCircle) :
    fourierCoeff (graphAxialDiagonalSlice s g) 1 = s / 2 * (1 + (fourier 1 g)⁻¹) ∧
    fourierCoeff (graphAxialDiagonalSlice s g) (-1) = s / 2 * (1 + fourier 1 g) := by
  rw [show graphAxialDiagonalSlice s g = fun t => 6 * s * fourier 0 t +
    (s / 2 * (1 + (fourier 1 g)⁻¹)) * fourier 1 t +
    (s / 2 * (1 + fourier 1 g)) * fourier (-1) t from funext (graphAxialDiagonalSlice_expansion s g)]
  constructor
  · rw [axial_threeCoefficients]
    norm_num [Pi.single_apply]
  · rw [axial_threeCoefficients]
    norm_num [Pi.single_apply]

theorem graph_phase_one_add_ne_zero (P : ℂ) (hP : 0 < P.re) : 1 + conj P / P ≠ 0 := by
  intro h
  have hP₀ : P ≠ 0 := by
    intro hz
    simp [hz] at hP
  have hSum : P + conj P = 0 := by
    calc
      _ = (1 + conj P / P) * P := by rw [add_mul, one_mul, div_mul_cancel₀ _ hP₀]
      _ = _ := by rw [h, zero_mul]
  have hre := congrArg Complex.re hSum
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  linarith only [hP, hre]

/-- The coefficient ratio is well-defined for every transverse point where
P has positive real part. -/
theorem graphAxialDiagonalSlice_ratio (s P : ℂ) (g : UnitAddCircle) (hs : s ≠ 0)
    (hP : 0 < P.re) (hPhase : fourier 1 g = conj P / P) :
    fourierCoeff (graphAxialDiagonalSlice s g) (-1) ≠ 0 ∧
    fourierCoeff (graphAxialDiagonalSlice s g) 1 /
      fourierCoeff (graphAxialDiagonalSlice s g) (-1) = (fourier 1 g)⁻¹ := by
  obtain ⟨ha, hb⟩ := graphAxialDiagonalSlice_coefficients s g
  have hD : 1 + fourier 1 g ≠ 0 := hPhase ▸ graph_phase_one_add_ne_zero P hP
  have hDen : s / 2 * (1 + fourier 1 g) ≠ 0 := mul_ne_zero (div_ne_zero hs (by norm_num)) hD
  have hFourier : fourier 1 g ≠ 0 := by
    have hm : fourier (-1) g * fourier 1 g = 1 := by rw [← fourier_add]; norm_num
    intro hz
    simp [hz] at hm
  refine ⟨by rw [hb]; exact hDen, ?_⟩
  rw [ha, hb]
  apply (div_eq_iff hDen).mpr
  rw [show (fourier 1 g)⁻¹ * (s / 2 * (1 + fourier 1 g)) =
    s / 2 * ((fourier 1 g)⁻¹ + (fourier 1 g)⁻¹ * fourier 1 g) by ring,
    inv_mul_cancel₀ hFourier, add_comm]

/-- Invariance under an axial affine reflection forces the inverse of the
graph phase to be its first negative character. This is the local identity
whose dependence on the transverse coordinate contradicts winding. -/
theorem graphAxialDiagonalSlice_reflection_requires (s P : ℂ) (g a : UnitAddCircle)
    (hs : s ≠ 0) (hP : 0 < P.re) (hPhase : fourier 1 g = conj P / P)
    (hReflect : ∀ t, graphAxialDiagonalSlice s g t = graphAxialDiagonalSlice s g (-t + a)) :
    (fourier 1 g)⁻¹ = fourier (-1) a := by
  let b := s / 2 * (1 + (fourier 1 g)⁻¹)
  let d := s / 2 * (1 + fourier 1 g)
  have hF : graphAxialDiagonalSlice s g = fun t => 6 * s * fourier 0 t +
      (d * fourier (-1) a) * fourier 1 t + (b * fourier 1 a) * fourier (-1) t := by
    funext t
    rw [hReflect t, graphAxialDiagonalSlice_expansion]
    simp only [fourier_add_point, fourier_neg_point, neg_neg, fourier_zero, b, d]
    ring
  have hCoeff : fourierCoeff (graphAxialDiagonalSlice s g) 1 = d * fourier (-1) a := by
    rw [hF, axial_threeCoefficients]
    norm_num [Pi.single_apply]
  have hRatio := graphAxialDiagonalSlice_ratio s P g hs hP hPhase
  calc
    _ = fourierCoeff (graphAxialDiagonalSlice s g) 1 /
        fourierCoeff (graphAxialDiagonalSlice s g) (-1) := hRatio.2.symm
    _ = _ := (div_eq_iff hRatio.1).2 (by
      rw [hCoeff, (graphAxialDiagonalSlice_coefficients s g).2]
      unfold d
      ring)

end

end PeriodicAcoustic.Class97
