import PeriodicAcoustic.Class97GraphLiteralAxial

/-! Positive ellipticity and all-energy exclusion for the literal graph tensor. -/

noncomputable section

open UnitAddTorus Set
open scoped Matrix BigOperators ContDiff

namespace PeriodicAcoustic.Class97

open private graphSeedDiagonal graphCosOne from PeriodicAcoustic.Class97GraphLiteralAxial
open private finiteRealFourier_pow from PeriodicAcoustic.Class97GraphFourier

private theorem graphLiteralCharacter_norm (t : UnitAddCircle) : ‖fourier 1 t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem graphLiteralProfile_one_le (t : UnitAddCircle) : 1 ≤ graphLiteralProfile t := by
  have hr : -1 ≤ (fourier 1 t).re := by
    have h := Complex.abs_re_le_norm (fourier 1 t)
    rw [graphLiteralCharacter_norm] at h
    exact (abs_le.mp h).1
  have hi : -1 ≤ ((fourier 1 t)^2).im := by
    have h := Complex.abs_im_le_norm ((fourier 1 t)^2)
    rw [norm_pow, graphLiteralCharacter_norm, one_pow] at h
    exact (abs_le.mp h).1
  unfold graphLiteralProfile
  linarith

private theorem graphLiteralSeed_offdiag (x : Cell) {i j : Fin 3} (h : i ≠ j) :
    graphLiteralSeed x i j = 0 := by
  simp [graphLiteralSeed, graphSeedDiagonal, h]

private theorem graphLiteralSeed_diagonal_lower (x : Cell) (i : Fin 3) :
    2 ≤ graphLiteralSeed x i i := by
  have hD : 3 ≤ graphSeedDiagonal i i := by
    fin_cases i <;> norm_num [graphSeedDiagonal, Matrix.diagonal_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  have hC : -1 ≤ graphCosOne (x 0) := by
    have h := Complex.abs_re_le_norm (fourier 1 (x 0))
    rw [graphLiteralCharacter_norm] at h
    exact (abs_le.mp h).1
  have hf := one_le_mul_of_one_le_of_one_le (graphLiteralProfile_one_le (x 1))
    (graphLiteralProfile_one_le (x 2))
  have hDC : 2 ≤ graphSeedDiagonal i i + graphCosOne (x 0) := by linarith
  simp only [graphLiteralSeed, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.one_apply, ite_true, mul_one]
  calc
    (2 : ℝ) = 1*2 := by ring
    _ ≤ _ := mul_le_mul hf hDC (by norm_num) ((by norm_num : 0 ≤ (1 : ℝ)).trans hf)

/-- The diagonal seed has a uniform positive ellipticity bound. -/
theorem graphLiteralSeed_elliptic : RealElliptic graphLiteralSeed 2 := by
  intro x v
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by rw [graphLiteralSeed_offdiag x (Ne.symm hj), zero_mul])]
  simpa only [pow_two] using
    mul_le_mul_of_nonneg_right (graphLiteralSeed_diagonal_lower x i) (sq_nonneg (v i))

theorem graphLiteralSeed_symmetric (x : Cell) (i j : Fin 3) :
    graphLiteralSeed x i j = graphLiteralSeed x j i := by
  by_cases h : i = j
  · rw [h]
  · rw [graphLiteralSeed_offdiag x h, graphLiteralSeed_offdiag x (Ne.symm h)]

theorem graphLiteralSeed_smooth (i j : Fin 3) :
    ContDiff ℝ ∞ (fun y => graphLiteralSeed (torusProjection y) i j) := by
  have hχ (k : Fin 3) : SmoothPeriodicScalar (fun x : Cell => fourier 1 (x k)) := by
    have he : (fun x : Cell => fourier 1 (x k)) =
        fun x => mFourier (Pi.single k 1) x := funext fun x => (mFourier_single x k).symm
    rw [he]
    exact (FiniteComplexFourier.character (Pi.single k 1)).smooth
  have hcos (k : Fin 3) : ContDiff ℝ ∞ (fun y => graphCosOne (torusProjection y k)) :=
    Complex.reCLM.contDiff.comp (hχ k)
  have hprof (k : Fin 3) : ContDiff ℝ ∞ (fun y => graphLiteralProfile (torusProjection y k)) :=
    ((contDiff_const.add ((hcos k).div_const 10)).add
      ((Complex.imCLM.contDiff.comp ((hχ k).pow 2)).div_const 10))
  simp only [graphLiteralSeed, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  exact ((hprof 1).mul (hprof 2)).mul (contDiff_const.add ((hcos 0).mul contDiff_const))

/-- The actual literal graph field is positive and has no flat energy,
using the reflection theorem for its straightened weak fibres. -/
theorem graphLiteralField_elliptic_noFlat
    (friedlander : Class03.FriedlanderReflectionTheorem) (r : ℝ) (hrSmall : |r| < 1) :
    (∃ b > 0, RealElliptic (graphLiteralField r) b) ∧ NoFlatOn (graphLiteralField r) univ := by
  let P := oneGraphPolynomial r
  let ψ := argumentHalfGraph P
  let Q (x : Cell) := (‖P x‖^2)^3
  have hrNorm : ‖(-(r : ℂ))‖ + ‖(0 : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] using hrSmall
  have hPf : FiniteComplexFourier P := smallGraphPolynomial_finite _ _
  have hPt : TransverseFunction P := smallGraphPolynomial_transverse _ _
  have hψt : TransverseFunction ψ := argumentHalfGraph_transverse hPt
  have hQt : TransverseFunction Q :=
    fun x y h => congrArg (fun z : ℂ => (‖z‖^2)^3) (hPt x y h)
  have hslit (x : Cell) : P x ∈ Complex.slitPlane := smallGraphPolynomial_slitPlane hrNorm x
  have hnz (x : Cell) : P x ≠ 0 := Complex.slitPlane_ne_zero (hslit x)
  have hG : SmoothPeriodicScalar (fun x => ((2 * ψ x : ℝ) : ℂ)) :=
    argumentHalfGraph_smooth hPf hslit
  have hψs : ContDiff ℝ ∞ (ψ ∘ torusProjection) := by
    have h := (contDiff_const (c := (1/2 : ℝ))).mul (Complex.reCLM.contDiff.comp hG)
    have he : (fun x : Phase => (1/2) * Complex.reCLM (((2 * ψ (torusProjection x) : ℝ) : ℂ))) =
        ψ ∘ torusProjection := by
      funext x
      simp only [Complex.reCLM_apply, Complex.ofReal_re, Function.comp_apply]
      ring
    rw [← he]
    exact h
  have hQs : ContDiff ℝ ∞ (Q ∘ torusProjection) :=
    Complex.reCLM.contDiff.comp
      (FiniteComplexFourier.ofReal (finiteRealFourier_pow (normSquared_finiteRealFourier hPf) 3)).smooth
  have hQc : Continuous Q := ((hPf.smooth.continuous.norm.pow 2).pow 3)
  obtain ⟨x₀, _, hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hQc.continuousOn
  have hmin (x : Cell) : Q x₀ ≤ Q x := hx (mem_univ x)
  have hpos : 0 < Q x₀ := pow_pos (pow_pos (norm_pos_iff.mpr (hnz x₀)) _) _
  have ha : (0 : ℝ) < 2 := by norm_num
  exact ⟨graphSymmetrize_elliptic hψt hψs ha hpos hmin graphLiteralSeed_elliptic,
    graphSymmetrize_noFlat_from_reflection friedlander ψ Q graphLiteralSeed hψt hQt hψs hQs
      graphLiteralSeed_smooth graphLiteralSeed_symmetric ha hpos hmin graphLiteralSeed_elliptic⟩

end PeriodicAcoustic.Class97
