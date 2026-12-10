import PeriodicAcoustic.Class97GraphLiteralFourier
import PeriodicAcoustic.Class37CirclePolynomialMomentum

/-! The actual three-dimensional Fourier coefficients at axial index +1. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped Matrix BigOperators ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class97

open Class37 Class43
open private graphCosOne graphSeedDiagonal from PeriodicAcoustic.Class97GraphLiteralAxial

theorem graphLiteralField_continuous (r : ℝ) (hrSmall : |r| < 1) (i j : Fin 3) :
    Continuous (fun x => graphLiteralField r x i j) := by
  let P := oneGraphPolynomial r
  let ψ := argumentHalfGraph P
  have hPr : ‖(-(r : ℂ))‖ + ‖(0 : ℂ)‖ < 1 := by
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_zero, add_zero] using hrSmall
  have hP : FiniteComplexFourier P := smallGraphPolynomial_finite _ _
  have hPc : Continuous P := hP.smooth.continuous
  have hPt : TransverseFunction P := smallGraphPolynomial_transverse _ _
  have hψt : TransverseFunction ψ := argumentHalfGraph_transverse hPt
  have hG : SmoothPeriodicScalar (fun x => ((2 * ψ x : ℝ) : ℂ)) :=
    argumentHalfGraph_smooth hP (smallGraphPolynomial_slitPlane hPr)
  have hψc : Continuous ψ := by
    have hEq : ψ = fun x => (1/2 : ℝ) * ((2 * ψ x : ℝ) : ℂ).re := by
      funext x
      simp only [Complex.ofReal_re]
      ring
    rw [hEq]
    exact continuous_const.mul (Complex.continuous_re.comp hG.continuous)
  have hR : Continuous (graphMirror ψ) := by
    apply continuous_pi
    intro k
    by_cases hk : k=0
    · subst k
      simp_rw [graphMirror_axial hψt]
      have hp : Continuous (fun t : ℝ => (t : UnitAddCircle)) :=
        QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous
      exact (continuous_apply 0).neg.add (hp.comp (continuous_const.mul hψc))
    · simp_rw [graphMirror_transverse ψ _ hk]
      exact continuous_apply k
  have hD (k : Fin 3) : Continuous (realCoordinateDeriv k (fun x => 2 * ψ x)) := by
    have h := (hG.coordinateDerivative k).continuous
    rw [coordinateDeriv_ofReal _ hG k] at h
    simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp h
  have hJ (k l : Fin 3) : Continuous (fun x => graphJacobian ψ x k l) := by
    fin_cases k <;> fin_cases l <;>
      simp only [graphJacobian, Matrix.of_apply] <;>
      first | exact hD 1 | exact hD 2 | exact continuous_const
  have hχ (k : Fin 3) : Continuous (fun x : Cell => fourier 1 (x k)) :=
    (fourier 1).continuous.comp (continuous_apply k)
  have hcos (k : Fin 3) : Continuous (fun x : Cell => graphCosOne (x k)) :=
    Complex.continuous_re.comp (hχ k)
  have hprof (k : Fin 3) : Continuous (fun x : Cell => graphLiteralProfile (x k)) := by
    exact ((continuous_const.add ((hcos k).div_const 10)).add
      ((Complex.continuous_im.comp ((hχ k).pow 2)).div_const 10))
  have hSeed (k l : Fin 3) : Continuous (fun x => graphLiteralSeed x k l) := by
    simp only [graphLiteralSeed, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    exact ((hprof 1).mul (hprof 2)).mul (continuous_const.add ((hcos 0).mul continuous_const))
  have hQt : TransverseFunction (fun x => (‖P x‖^2)^3) :=
    fun x y h => congrArg (fun z : ℂ => (‖z‖^2)^3) (hPt x y h)
  have he (x : Cell) : graphLiteralField r x i j = (‖P x‖^2)^3 *
      (graphLiteralSeed x i j + ∑ k, ∑ l, graphJacobian ψ x i k *
        graphLiteralSeed (graphMirror ψ x) k l * graphJacobian ψ x j l) := by
    unfold graphLiteralField
    rw [graphSymmetrize_eq_seed_plus_reflected hψt hQt graphLiteralSeed]
    have hh := congrFun (congrFun (graphReflectTensor_jacobian hψt graphLiteralSeed x) i) j
    rw [shear_sum_congruence] at hh
    change graphReflectTensor ψ graphLiteralSeed x i j = _ at hh
    rw [hh]
  simp_rw [he]
  apply ((hPc.norm.pow 2).pow 3).mul
  apply (hSeed i j).add
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  exact ((hJ i k).mul ((hSeed k l).comp hR)).mul (hJ j l)

attribute [local instance] circleHaarMeasureSpace

local instance graphLiteralCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem transverseIntegralCharacter (n : Fin 2 → ℤ) :
    (∫ y : TransverseCell, mFourier n y) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 n
  simpa only [ContinuousMap.inner_toLp, mFourierLp, ← mFourier_neg, neg_zero, mFourier_zero,
    ContinuousMap.one_apply, map_one, mul_one, one_mul, eq_comm] using h

private theorem transverseFourier_scaledCharacter (b : ℂ) (n m : Fin 2 → ℤ) :
    mFourierCoeff (fun y : TransverseCell => b*mFourier n y) m = if n = m then b else 0 := by
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  simp_rw [mul_left_comm (mFourier (-m) _) b, ← mFourier_add]
  rw [integral_const_mul, transverseIntegralCharacter]
  by_cases h : n = m
  · subst n
    simp
  · have hn : -m+n ≠ 0 := by
      intro he
      apply h
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using he)
    simp [h, hn]

private theorem transverseFourier_doubleSum (S T : Finset ℤ) (b : ℤ → ℤ → ℂ)
    (m : Fin 2 → ℤ) :
    mFourierCoeff (fun y : TransverseCell => ∑ k ∈ S, ∑ l ∈ T, b k l * mFourier (![k,l]) y) m =
      ∑ k ∈ S, ∑ l ∈ T, if (![k,l] : Fin 2 → ℤ) = m then b k l else 0 := by
  have hf (k l : ℤ) :
      Integrable (fun y : TransverseCell => mFourier (-m) y * (b k l * mFourier (![k,l]) y)) := by
    have hc : Continuous (fun y : TransverseCell =>
        mFourier (-m) y * (b k l * mFourier (![k,l]) y)) :=
      (mFourier (-m)).continuous.mul (continuous_const.mul (mFourier (![k,l])).continuous)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold mFourierCoeff
  simp_rw [smul_eq_mul, Finset.mul_sum, integral_finsetSum _ (fun k _ =>
    integrable_finsetSum _ (fun l _ => hf k l)), integral_finsetSum _ (fun l _ => hf _ l)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  exact transverseFourier_scaledCharacter (b k l) ![k,l] m

private theorem graphTransverseCharacter (y : TransverseCell) (k l : ℤ) :
    (fourier 1 (y 0))^k * (fourier 1 (y 1))^l = mFourier (![k,l] : Fin 2 → ℤ) y := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_zpow_one, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The three-dimensional +1 axial Fourier coefficient is the literal finite
Laurent coefficient, including outside its support rectangle. -/
theorem graphLiteralFourierCoeff_positive (r : ℝ) (hr : r ≠ 0) (hrSmall : |r|<1)
    (k l : ℤ) (i j : Fin 3) :
    mFourierCoeff (fun x : Cell => (graphLiteralField r x i j : ℂ))
      (Fin.cases 1 (![k,l] : Fin 2 → ℤ)) = graphPositiveFullAngularCoeff (r : ℂ) k l i j := by
  let α (x : Cell) := graphLiteralField r x i j
  let b (k l : ℤ) := graphPositiveFullAngularCoeff (r : ℂ) k l i j
  let m : Fin 2 → ℤ := ![k,l]
  change axialProfileCoeff α (Fin.cases 1 m) = b k l
  rw [← mFourierCoeff_axialSliceFourierCoeff α (graphLiteralField_continuous r hrSmall i j)]
  have hSlice : (fun y => axialSliceFourierCoeff α y 1) = fun y =>
      ∑ a ∈ Finset.Icc (-5 : ℤ) 6, ∑ c ∈ Finset.Icc (-2 : ℤ) 2,
        b a c * (fourier 1 (y 0))^a * (fourier 1 (y 1))^c := by
    funext y
    exact graphLiteralAxialSlice_fourier_series r hr hrSmall y i j
  rw [hSlice]
  simp_rw [mul_assoc, graphTransverseCharacter]
  rw [transverseFourier_doubleSum]
  have hLabel (a c : ℤ) : (![a,c] : Fin 2 → ℤ) = m ↔ a=k ∧ c=l := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp_rw [hLabel]
  let S := Finset.Icc (-5 : ℤ) 6
  let T := Finset.Icc (-2 : ℤ) 2
  change (∑ a ∈ S, ∑ c ∈ T, if a=k ∧ c=l then b a c else 0) = b k l
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single_of_mem k hk]
    · simp only [true_and, Finset.sum_ite_eq']
      by_cases hl : l ∈ T
      · simp only [hl, ite_true]
      · have hz : b k l = 0 := by
          apply congrFun (congrFun (graphPositiveFullAngularCoeff_zero_outside hrC _) i) j
          simp only [T, Finset.mem_Icc] at hl
          omega
        simp only [hl, ite_false, hz]
    · intro a _ ha
      simp [ha]
  · have hz : b k l = 0 := by
      apply congrFun (congrFun (graphPositiveFullAngularCoeff_zero_outside hrC _) i) j
      simp only [S, Finset.mem_Icc] at hk
      omega
    rw [hz]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ k := fun h => hk (h ▸ ha)
    simp [hne]

end PeriodicAcoustic.Class97
