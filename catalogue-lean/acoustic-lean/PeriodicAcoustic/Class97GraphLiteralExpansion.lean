import PeriodicAcoustic.Class97GraphLiteralHull
import PeriodicAcoustic.ShellGradientProduct

/-! Exact everywhere Fourier expansion of the literal graph tensor. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class97

open private finite_fourier_expansion_ae from PeriodicAcoustic.ShellGradientProduct
attribute [local instance] circleHaarMeasureSpace

local instance graphExpansionCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance graphExpansionCircleOpenPositive : (volume : Measure UnitAddCircle).IsOpenPosMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle : Measure UnitAddCircle).IsOpenPosMeasure

private theorem graphLiteral_support_mem_modeCube (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (n : Index) (h : graphLiteralCoefficientMatrix r n ≠ 0) : n ∈ modeCube 6 := by
  have hn := graphLiteralCoefficientMatrix_support_bounds r hr hrSmall n h
  rcases hn with ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩
  rw [modeCube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  fin_cases i
  · change -6 ≤ n 0 ∧ n 0 ≤ 6
    omega
  · change -6 ≤ n 1 ∧ n 1 ≤ 6
    omega
  · change -6 ≤ n 2 ∧ n 2 ≤ 6
    omega

/-- The literal graph tensor equals its finite Fourier sum at every point,
with the original Fourier coefficients as weights. -/
theorem graphLiteralField_fourier_expansion (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (i j : Fin 3) (x : Cell) :
    (graphLiteralField r x i j : ℂ) =
      ∑ n ∈ modeCube 6, graphLiteralCoefficientMatrix r n i j * mFourier n x := by
  let A : C(Cell,ℂ) :=
    ⟨fun x => (graphLiteralField r x i j : ℂ),
      Complex.continuous_ofReal.comp (graphLiteralField_continuous r hrSmall i j)⟩
  let f := A.toLp 2 (volume : Measure Cell) ℂ
  let S := modeCube 6
  have hCoeff (n : Index) : mFourierCoeff f n = graphLiteralCoefficientMatrix r n i j := by
    rw [show f = A.toLp 2 (volume : Measure Cell) ℂ from rfl, mFourierCoeff_toLp]
    rfl
  have hOut (n : Index) (hn : n ∉ S) : mFourierCoeff f n = 0 := by
    rw [hCoeff]
    have h := not_imp_not.mpr (graphLiteral_support_mem_modeCube r hr hrSmall n) hn
    rw [not_not] at h
    rw [h]
    rfl
  have hExp := finite_fourier_expansion_ae f S hOut
  have hAe (n : Index) :
      ∀ᵐ x ∂(volume : Measure Cell), f x = A x :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure Cell) A
  have hEq : ∀ᵐ x ∂(volume : Measure Cell),
      A x = ∑ n ∈ S, graphLiteralCoefficientMatrix r n i j * mFourier n x := by
    filter_upwards [hExp, hAe 0] with x hx hy
    simpa only [hCoeff, hy] using hx
  have hc : Continuous (fun x : Cell =>
      ∑ n ∈ S, graphLiteralCoefficientMatrix r n i j * mFourier n x) :=
    continuous_finsetSum _ (fun n _ => continuous_const.mul (mFourier n).continuous)
  exact congrFun (Measure.eq_of_ae_eq hEq A.continuous hc) x

/-- Finite support in the exact representation needed for affine
Fourier covariance. -/
theorem graphLiteralField_finiteComplexFourier (r : ℝ) (hr : r ≠ 0) (hrSmall : |r| < 1)
    (i j : Fin 3) : FiniteComplexFourier (fun x => (graphLiteralField r x i j : ℂ)) := by
  simp_rw [graphLiteralField_fourier_expansion r hr hrSmall i j]
  exact FiniteComplexFourier.finset_sum (modeCube 6) _
    (fun n _ => (FiniteComplexFourier.constant _).mul (FiniteComplexFourier.character n))

end PeriodicAcoustic.Class97
