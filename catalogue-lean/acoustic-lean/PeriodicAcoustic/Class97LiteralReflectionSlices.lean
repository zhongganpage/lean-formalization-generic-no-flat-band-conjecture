import PeriodicAcoustic.Class97HullNoReflection
import PeriodicAcoustic.Class97GraphLiteralAxial

/-! The literal graph profile gives the transverse diagonal identities
required by the hull reflection classification. -/

noncomputable section

open MeasureTheory AddCircle UnitAddTorus
open scoped Matrix ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class97

open private oneGraphPolynomial_eq from PeriodicAcoustic.Class97GraphExampleDerivative
open private graphSeedDiagonal graphCosOne from PeriodicAcoustic.Class97GraphLiteralAxial

/-- Hold the transverse circle coordinate fixed while taking an axial slice. -/
def literalReflectionHeight (r : ℝ) (y : UnitAddCircle) : ℝ :=
  2 * argumentHalfGraph (oneGraphPolynomial r) ![0,y,0]

def literalReflectionScale (r : ℝ) (y z : UnitAddCircle) : ℝ :=
  ‖oneGraphPolynomial r ![0,y,0]‖ ^ 6 * graphLiteralProfile y * graphLiteralProfile z

private theorem graph_reflected_diag {ψ : Cell → ℝ} (hψ : TransverseFunction ψ)
    (A : Field) (x : Cell) :
    graphReflectTensor ψ A x 1 1 = A (graphMirror ψ x) 1 1 ∧
      graphReflectTensor ψ A x 2 2 = A (graphMirror ψ x) 2 2 := by
  have h := graphReflectTensor_jacobian hψ A x
  have h₁ := congrFun (congrFun h 1) 1
  have h₂ := congrFun (congrFun h 2) 2
  have h₁' : graphReflectTensor ψ A x 1 1 =
      ((![0, 1, 0] : Fin 3 → ℝ) ᵥ* fieldMatrix A (graphMirror ψ x)) 1 := by
    simpa [graphJacobian, Matrix.mul_apply, Fin.sum_univ_three] using h₁
  have h₂' : graphReflectTensor ψ A x 2 2 =
      ((![0, 0, 1] : Fin 3 → ℝ) ᵥ* fieldMatrix A (graphMirror ψ x)) 2 := by
    simpa [graphJacobian, Matrix.mul_apply, Fin.sum_univ_three] using h₂
  rw [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three] at h₁' h₂'
  exact ⟨by simpa [fieldMatrix] using h₁', by simpa [fieldMatrix] using h₂'⟩

/-- The graph derivatives do not appear on either transverse diagonal. -/
theorem graphLiteralField_transverse_diagonals (r : ℝ) (t y z : UnitAddCircle) :
    let a := (fourier 1 t).re
    let b := (fourier 1 (-t + (literalReflectionHeight r y : UnitAddCircle))).re
    graphLiteralField r ![t,y,z] 1 1 = literalReflectionScale r y z * (6 + a + b) ∧
      graphLiteralField r ![t,y,z] 2 2 = literalReflectionScale r y z * (8 + a + b) := by
  let x : Cell := ![t, y, z]
  let P := oneGraphPolynomial r
  let ψ := argumentHalfGraph P
  have hP : TransverseFunction P := smallGraphPolynomial_transverse _ _
  have hψ := argumentHalfGraph_transverse hP
  have hQ : TransverseFunction (fun x => (‖P x‖^2)^3) :=
    fun p q hpq => congrArg (fun u : ℂ => (‖u‖^2)^3) (hP p q hpq)
  have hEq : P x = P ![0, y, 0] := by
    change oneGraphPolynomial r x = oneGraphPolynomial r ![0, y, 0]
    rw [oneGraphPolynomial_eq, oneGraphPolynomial_eq]
    rfl
  have hAxial : graphMirror (argumentHalfGraph P) x 0 = -t + (literalReflectionHeight r y : UnitAddCircle) := by
    rw [graphMirror_axial hψ]
    simp only [literalReflectionHeight, argumentHalfGraph, hEq]
    rfl
  have hpow : (‖P ![0, y, 0]‖ ^ 2) ^ 3 = ‖P ![0, y, 0]‖ ^ 6 :=
    (pow_mul _ 2 3).symm
  have h₁ := graphSymmetrize_eq_seed_plus_reflected hψ hQ graphLiteralSeed x 1 1
  have h₂ := graphSymmetrize_eq_seed_plus_reflected hψ hQ graphLiteralSeed x 2 2
  have hR := graph_reflected_diag hψ graphLiteralSeed x
  have hy : graphMirror (argumentHalfGraph P) x 1 = y := graphMirror_transverse ψ x (j := 1) (by decide)
  have hz : graphMirror (argumentHalfGraph P) x 2 = z := graphMirror_transverse ψ x (j := 2) (by decide)
  change graphLiteralField r x 1 1 = _ ∧ graphLiteralField r x 2 2 = _
  change graphLiteralField r x 1 1 = _ at h₁
  change graphLiteralField r x 2 2 = _ at h₂
  rw [h₁, h₂, hR.1, hR.2, hEq, hpow]
  simp only [graphLiteralSeed, graphSeedDiagonal, graphCosOne, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, hy, hz, hAxial, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
    literalReflectionScale]
  have hx₀ : x 0 = t := rfl
  have hx₁ : x 1 = y := rfl
  have hx₂ : x 2 = z := rfl
  have hd₁ : (![3, 3, 4] : Fin 3 → ℝ) 1 = 3 := rfl
  have hd₂ : (![3, 3, 4] : Fin 3 → ℝ) 2 = 4 := rfl
  simp only [hx₀, hx₁, hx₂, hd₁, hd₂, P]
  constructor <;> ring

private theorem first_character_coe_re (y : ℝ) : (fourier 1 (y : UnitAddCircle)).re =
    Real.cos (2 * Real.pi * y) := by
  rw [fourier_coe_apply, ← Complex.exp_ofReal_mul_I_re (2 * Real.pi * y)]
  congr 2
  push_cast
  ring

private theorem first_character_sq_coe_im (y : ℝ) : ((fourier 1 (y : UnitAddCircle))^2).im =
    Real.sin (4 * Real.pi * y) := by
  rw [pow_two, ← fourier_add, fourier_coe_apply, ← Complex.exp_ofReal_mul_I_im (4 * Real.pi * y)]
  congr 2
  push_cast
  ring

theorem graphLiteralProfile_at_real (y : ℝ) : graphLiteralProfile (y : UnitAddCircle) = chiralProfile y := by
  simp only [graphLiteralProfile, chiralProfile, first_character_coe_re, first_character_sq_coe_im]

private theorem graphLiteralProfile_pos (y : UnitAddCircle) : 0 < graphLiteralProfile y := by
  have hn : ‖fourier 1 y‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hn₂ : ‖(fourier 1 y)^2‖ = 1 := by rw [norm_pow, hn, one_pow]
  have h₁ := neg_le_of_abs_le (Complex.abs_re_le_norm (fourier 1 y))
  have h₂ := neg_le_of_abs_le (Complex.abs_im_le_norm ((fourier 1 y)^2))
  rw [hn] at h₁
  rw [hn₂] at h₂
  unfold graphLiteralProfile
  linarith only [h₁, h₂]

theorem graphReflection_normSq_at_real (r y : ℝ) :
    ‖oneGraphPolynomial r ![0,(y : UnitAddCircle),0]‖^2 =
      1 + r^2 - 2 * r * Real.cos (2 * Real.pi * y) := by
  let w := fourier 1 (y : UnitAddCircle)
  have hn : ‖w‖ = 1 := by rw [show w = fourier 1 _ from rfl, fourier_apply, Circle.norm_coe]
  have hs : w.re*w.re + w.im*w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
  have hw : w.re = Real.cos (2 * Real.pi * y) := first_character_coe_re y
  rw [← hw, oneGraphPolynomial_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (1 - (r : ℂ) * w).re * (1 - (r : ℂ) * w).re +
      (1 - (r : ℂ) * w).im * (1 - (r : ℂ) * w).im = _
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    zero_sub]
  linear_combination r^2 * hs


local instance literalReflectionUnitLength : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private theorem integral_real_first_character :
    (∫ t : UnitAddCircle, (fourier 1 t).re ∂AddCircle.haarAddCircle) = 0 := by
  have hf : Integrable (fun t : UnitAddCircle => fourier 1 t) AddCircle.haarAddCircle :=
    (fourier 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 1) 0
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul] at h
  norm_num [Pi.single_apply] at h
  have h' : (∫ t : UnitAddCircle, fourier 1 t ∂AddCircle.haarAddCircle) = 0 := by
    simpa only [fourier_one] using h
  rw [show (∫ t : UnitAddCircle, (fourier 1 t).re ∂AddCircle.haarAddCircle) =
    (∫ t : UnitAddCircle, fourier 1 t ∂AddCircle.haarAddCircle).re from integral_re hf,
    h', Complex.zero_re]

private theorem integral_mixed_axial_cosines (a s : ℝ) (g : UnitAddCircle) :
    (∫ t : UnitAddCircle, s * (a + (fourier 1 t).re + (fourier 1 (-t + g)).re)
      ∂AddCircle.haarAddCircle) = s * a := by
  let f : UnitAddCircle → ℝ := fun t => (fourier 1 t).re
  let fr : UnitAddCircle → ℝ := fun t => f (-t + g)
  have hf : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  have hfr : Continuous fr := hf.comp (continuous_neg.add continuous_const)
  have hf' : Integrable f AddCircle.haarAddCircle :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfr' : Integrable fr AddCircle.haarAddCircle :=
    hfr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fr)
  have hs : (∫ t, fr t ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) = 0 := by
    unfold fr
    rw [integral_neg_eq_self (fun t : UnitAddCircle => f (t + g)) AddCircle.haarAddCircle,
      integral_add_right_eq_self (μ := AddCircle.haarAddCircle) f g]
    exact integral_real_first_character
  change (∫ t, s * (a + f t + fr t) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) = _
  rw [integral_const_mul]
  change s * (∫ t, (((fun _ : UnitAddCircle => a) + f) + fr) t
    ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)) = _
  have hSum₁ : (∫ t, (((fun _ : UnitAddCircle => a) + f) + fr) t ∂AddCircle.haarAddCircle) =
      (∫ t, ((fun _ : UnitAddCircle => a) + f) t ∂AddCircle.haarAddCircle) +
        ∫ t, fr t ∂AddCircle.haarAddCircle := integral_add ((integrable_const a).add hf') hfr'
  have hSum₂ : (∫ t, ((fun _ : UnitAddCircle => a) + f) t ∂AddCircle.haarAddCircle) =
      (∫ _ : UnitAddCircle, a ∂AddCircle.haarAddCircle) +
        ∫ t, f t ∂AddCircle.haarAddCircle := integral_add (integrable_const a) hf'
  rw [hSum₁, hSum₂, hs]
  change s * ((∫ t : UnitAddCircle, a ∂AddCircle.haarAddCircle) +
    (∫ t : UnitAddCircle, (fourier 1 t).re ∂AddCircle.haarAddCircle) + 0) = _
  rw [integral_real_first_character]
  simp

theorem graphLiteralField_transverse_averages (r : ℝ) (y z : UnitAddCircle) :
    class97AxialDiagonalAverage (graphLiteralField r) 1 y z = 6 * literalReflectionScale r y z ∧
      class97AxialDiagonalAverage (graphLiteralField r) 2 y z = 8 * literalReflectionScale r y z := by
  unfold class97AxialDiagonalAverage
  constructor
  · calc
      _ = ∫ t : UnitAddCircle, literalReflectionScale r y z *
          (6 + (fourier 1 t).re + (fourier 1 (-t + (literalReflectionHeight r y : UnitAddCircle))).re)
          ∂AddCircle.haarAddCircle := integral_congr_ae (Filter.Eventually.of_forall
            (fun t => (graphLiteralField_transverse_diagonals r t y z).1))
      _ = _ := (integral_mixed_axial_cosines _ _ _).trans (mul_comm _ _)
  · calc
      _ = ∫ t : UnitAddCircle, literalReflectionScale r y z *
          (8 + (fourier 1 t).re + (fourier 1 (-t + (literalReflectionHeight r y : UnitAddCircle))).re)
          ∂AddCircle.haarAddCircle := integral_congr_ae (Filter.Eventually.of_forall
            (fun t => (graphLiteralField_transverse_diagonals r t y z).2))
      _ = _ := (integral_mixed_axial_cosines _ _ _).trans (mul_comm _ _)

theorem graphLiteralAxialDiagonalSlice (r : ℝ) (t y z : UnitAddCircle) :
    (graphLiteralField r ![t,y,z] 1 1 : ℂ) =
      graphAxialDiagonalSlice (literalReflectionScale r y z) (literalReflectionHeight r y : UnitAddCircle) t := by
  rw [(graphLiteralField_transverse_diagonals r t y z).1]
  have hcos (u : UnitAddCircle) : ((fourier 1 u).re : ℂ) = graphAxialCosine u := by
    rw [graphAxialCosine, Complex.re_eq_add_conj, fourier_neg]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, hcos, graphAxialDiagonalSlice]
  ring

/-- Multiplication by the prescribed Q³ remains asymmetric for small r.
Here the pointwise axial diagonal and both averaged diagonal inputs are
identified with the original graph tensor. -/
theorem graphLiteralField_noAffineReflection_from_hull :
    ∃ δ > (0 : ℝ), ∀ r, |r| < δ →
      ∀ (S T : HullMatrix) (b : Fin 3 → ℝ),
        S * T = 1 →
        (∀ v, IsClass97HullEdge v → IsClass97HullEdge (T *ᵥ v)) →
        T.det = -1 → T ≠ -1 →
        (∃ x, class97HullSpatialLift T b x = x) →
        ¬ ∀ x, fieldMatrix (graphLiteralField r) (class97HullCell (class97HullSpatialLift T b x)) =
          class97HullSpatialLinear T * fieldMatrix (graphLiteralField r) (class97HullCell x) *
            (class97HullSpatialLinear T)ᵀ := by
  obtain ⟨δ₀, hδ₀, hSmall⟩ := chiralWeightedProfile_noReflection_small
  refine ⟨min δ₀ 1, lt_min hδ₀ (by norm_num), fun r hr S T b hInv hEdge hDet hNot hFix => ?_⟩
  have hr₀ : |r| < δ₀ := hr.trans_le (min_le_left _ _)
  have hr₁ : |r| < 1 := hr.trans_le (min_le_right _ _)
  have hrNorm : ‖(-(r : ℂ))‖ + ‖(0 : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hr₁
  let P (x : ℝ) := oneGraphPolynomial r ![0,(x : UnitAddCircle),0]
  let g (x : ℝ) := literalReflectionHeight r (x : UnitAddCircle)
  let scale (x : ℝ) : ℂ := literalReflectionScale r (x : UnitAddCircle) 0
  have hP (x : Cell) : 0 < (oneGraphPolynomial r x).re := smallGraphPolynomial_re_pos hrNorm x
  have hNZ (x : Cell) : oneGraphPolynomial r x ≠ 0 :=
    Complex.slitPlane_ne_zero (smallGraphPolynomial_slitPlane hrNorm x)
  have hPcon : Continuous P := by
    have hp (y : ℝ) : P y = 1 - (r : ℂ) * fourier 1 (y : UnitAddCircle) :=
      oneGraphPolynomial_eq r ![0,(y : UnitAddCircle),0]
    rw [show P = fun y : ℝ => 1 - (r : ℂ) * fourier 1 (y : UnitAddCircle) from funext hp]
    simp_rw [fourier_coe_apply]
    fun_prop
  have hArg : Continuous fun x => (P x).arg := by
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt (Complex.arg ∘ P) x
    have hx : P x ∈ Complex.slitPlane :=
      smallGraphPolynomial_slitPlane hrNorm ![0,(x : UnitAddCircle),0]
    exact (Complex.continuousAt_arg hx).comp hPcon.continuousAt
  have hg : Continuous g := continuous_const.mul (hArg.neg.div_const _)
  have hperiod : Function.Periodic g 1 := by
    intro y
    simp only [g, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hPhase (y : ℝ) : fourier 1 (g y : UnitAddCircle) = conj (P y) / P y :=
    argumentHalfGraph_phase hNZ ![0,(y : UnitAddCircle),0]
  have hscale_pos (y z : UnitAddCircle) : 0 < literalReflectionScale r y z := by
    unfold literalReflectionScale
    exact mul_pos (mul_pos (pow_pos (norm_pos_iff.mpr (hNZ _)) _) (graphLiteralProfile_pos _))
      (graphLiteralProfile_pos _)
  let cY := 6 * graphLiteralProfile 0
  let cZ := 8 * ‖oneGraphPolynomial r ![0,0,0]‖^6 * graphLiteralProfile 0
  have hCY : cY ≠ 0 := (mul_pos (by norm_num) (graphLiteralProfile_pos _)).ne'
  have hCZ : cZ ≠ 0 := (mul_pos (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr (hNZ _)) _))
    (graphLiteralProfile_pos _)).ne'
  apply class97_noAffineReflection_of_diagonal_slices (fieldMatrix (graphLiteralField r)) S T b r cY cZ scale P g
    hInv hEdge hDet hNot hFix (fun y => Complex.ofReal_ne_zero.mpr (hscale_pos _ _).ne')
    (fun x => hP _) hg hperiod hPhase (fun y t => graphLiteralAxialDiagonalSlice r t y 0) hCY hCZ
  · intro y
    rw [(graphLiteralField_transverse_averages r (y : UnitAddCircle) 0).1]
    unfold literalReflectionScale cY chiralWeightedProfile
    have hp : ‖oneGraphPolynomial r ![0,(y : UnitAddCircle),0]‖ ^ 6 =
        (‖oneGraphPolynomial r ![0,(y : UnitAddCircle),0]‖ ^ 2) ^ 3 := pow_mul _ 2 3
    rw [hp, graphReflection_normSq_at_real, graphLiteralProfile_at_real]
    ring
  · intro z
    rw [(graphLiteralField_transverse_averages r 0 (z : UnitAddCircle)).2]
    unfold literalReflectionScale cZ
    rw [graphLiteralProfile_at_real]
    ring
  · exact hSmall r hr₀

end PeriodicAcoustic.Class97
