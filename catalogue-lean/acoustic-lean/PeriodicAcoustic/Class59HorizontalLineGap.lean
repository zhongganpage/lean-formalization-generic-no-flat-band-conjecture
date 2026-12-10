import PeriodicAcoustic.Class59LineMatrixBase
import PeriodicAcoustic.Class59LiteralPairCaps

/-! Horizontal coefficients are grouped before taking absolute bounds.
They have the common nonnegative axial cosine loss on all off-diagonals. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class59

private def horizontalConstant : Fin 4 → ℚ := ![105/100,315/100,182/100,294/100]
private def horizontalSlope : Fin 4 → ℚ := ![60/100,180/100,300/100,220/100]
private def realCoefficient (q : ℚ) : GaussianRat := QuadraticAlgebra.C q

private def horizontalMode : TransverseMode := ![1,0]

private def horizontalLossStencil : TransverseStencil :=
  [(0,1),(horizontalMode,realCoefficient (-1/2)),(-horizontalMode,realCoefficient (-1/2))]

private def horizontalFirstStencil : TransverseStencil :=
  [(horizontalMode,realCoefficient (3/20)),(0,realCoefficient (-3/40)),
    (![2,0],realCoefficient (-3/40))]

private def horizontalEntryStencil (i j : RetainedRow) : TransverseStencil :=
  if i = j then stencilConstant (realCoefficient (horizontalConstant i.1)) ++
    stencilScale (realCoefficient (horizontalSlope i.1)) horizontalLossStencil
  else if retainedLabel i-retainedLabel j = 1 then
    stencilScale (signedMomentumGaussian (retainedLabel i) (retainedLabel j)) horizontalFirstStencil
  else if retainedLabel i-retainedLabel j = -1 then
    stencilScale (signedMomentumGaussian (retainedLabel i) (retainedLabel j))
      (stencilStar horizontalFirstStencil)
  else []

set_option maxHeartbeats 4000000 in
private theorem horizontalCoefficient_exact (i j : RetainedRow) (q : retainedTransverseSupport) :
    (if lineKeeps 0 q.1 then retainedSignedCoefficient q.1 i j else 0) =
      stencilCoefficient (horizontalEntryStencil i j) q.1 := by
  have h : ∀ (i j : RetainedRow) (q : retainedTransverseSupport),
      (if lineKeeps 0 q.1 then retainedSignedCoefficient q.1 i j else 0) =
        stencilCoefficient (horizontalEntryStencil i j) q.1 := by
    intro i
    rcases i with ⟨a,s⟩
    fin_cases a <;> cases s <;> decide +kernel
  exact h i j q

private theorem horizontalEntry_support (i j : RetainedRow) (p : TransverseMode × GaussianRat)
    (hp : p ∈ horizontalEntryStencil i j) : p.1 ∈ retainedTransverseSupport := by
  have h : ∀ i j : RetainedRow, (horizontalEntryStencil i j).all
      (fun p => decide (p.1 ∈ retainedTransverseSupport)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h i j) p hp)

private theorem retainedMatrixOnLine_horizontal_eval (y : Class43.TransverseCell) (i j : RetainedRow) :
    retainedMatrixOnLine 0 y i j = stencilEval (horizontalEntryStencil i j) y := by
  rw [stencilEval_eq_finset_sum _ _ (horizontalEntry_support i j)]
  unfold retainedMatrixOnLine
  apply Finset.sum_congr rfl
  intro q hq
  rw [← horizontalCoefficient_exact i j ⟨q,hq⟩]
  by_cases h : lineKeeps 0 q <;> simp [h,retainedComplexCoefficient_apply]

private theorem mFourier_horizontal (m : ℤ) (y : Class43.TransverseCell) :
    mFourier (![m,0] : TransverseMode) y = fourier m (y 0) := by
  simp [mFourier, Fin.prod_univ_two, fourier_apply]

private theorem horizontalLossStencil_eval (y : Class43.TransverseCell) :
    stencilEval horizontalLossStencil y = (axialCosineLoss y : ℂ) := by
  have hχ : mFourier horizontalMode y = fourier 1 (y 0) := mFourier_horizontal 1 y
  simp [horizontalLossStencil,stencilEval,mFourier_zero,mFourier_neg,hχ,realCoefficient,
    axialCosineLoss,Complex.re_eq_add_conj]
  ring

private theorem horizontalFirstStencil_eval (y : Class43.TransverseCell) :
    stencilEval horizontalFirstStencil y = firstOnLine 0 y := by
  let z : ℂ := fourier 1 (y 0)
  have hχ : mFourier horizontalMode y = z := mFourier_horizontal 1 y
  have hχ₂ : mFourier (![2,0] : TransverseMode) y = z*z := by
    rw [mFourier_horizontal,← fourier_add]
    rfl
  have hu : conj z*z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    have h : ‖z‖ = 1 := by rw [← hχ, transverseCharacter_norm]
    rw [h]
    norm_num
  rw [firstOnLine_horizontal]
  change stencilEval horizontalFirstStencil y = (3/20 : ℂ)*((1-z.re : ℝ) : ℂ)*z
  simp [horizontalFirstStencil,stencilEval,mFourier_zero,hχ,hχ₂,realCoefficient,Complex.re_eq_add_conj]
  linear_combination (3/40 : ℂ)*hu

private theorem horizontalDiag_eval (y : Class43.TransverseCell) (i : RetainedRow) :
    retainedMatrixOnLine 0 y i i =
      (((horizontalConstant i.1 : ℝ)+(horizontalSlope i.1 : ℝ)*axialCosineLoss y : ℝ) : ℂ) := by
  rw [retainedMatrixOnLine_horizontal_eval]
  simp [horizontalEntryStencil,stencilEval_append,stencilEval_constant,stencilEval_scale,
    horizontalLossStencil_eval,realCoefficient]

private def horizontalOffBound (i j : RetainedRow) : ℚ :=
  if retainedLabel i-retainedLabel j = 1 ∨ retainedLabel i-retainedLabel j = -1 then
    (3/20)*gaussianCoefficientAbsBound (signedMomentumGaussian (retainedLabel i) (retainedLabel j))
  else 0

private theorem horizontalOffBound_symm (i j : RetainedRow) :
    horizontalOffBound i j = horizontalOffBound j i := by
  have h : ∀ i j : RetainedRow, horizontalOffBound i j = horizontalOffBound j i := by decide +kernel
  exact h i j

private theorem horizontalOffBound_nonneg (i j : RetainedRow) :
    0 ≤ horizontalOffBound i j := by
  unfold horizontalOffBound gaussianCoefficientAbsBound
  split <;> positivity

private theorem horizontalOffBound_row (i : RetainedRow) :
    gap (i.1.castAdd 2) ≤ horizontalConstant i.1 ∧
      (∑ j : RetainedRow, horizontalOffBound i j) ≤ horizontalSlope i.1 := by
  have h : ∀ i : RetainedRow, gap (i.1.castAdd 2) ≤ horizontalConstant i.1 ∧
      (∑ j : RetainedRow, horizontalOffBound i j) ≤ horizontalSlope i.1 := by decide +kernel
  exact h i

private theorem horizontalLoss_nonneg (y : Class43.TransverseCell) : 0 ≤ axialCosineLoss y := by
  have hχ := transverseCharacter_norm horizontalMode y
  rw [show mFourier horizontalMode y = fourier 1 (y 0) from mFourier_horizontal 1 y] at hχ
  exact sub_nonneg.mpr ((abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hχ)).2)

private theorem horizontalEntry_norm (y : Class43.TransverseCell) (i j : RetainedRow) (hij : i ≠ j) :
    ‖retainedMatrixOnLine 0 y i j‖ ≤ (horizontalOffBound i j : ℝ)*axialCosineLoss y := by
  rw [retainedMatrixOnLine_horizontal_eval]
  let n := retainedLabel i-retainedLabel j
  let z := signedMomentumGaussian (retainedLabel i) (retainedLabel j)
  have hFirst := firstOnLine_horizontal_norm y
  change ‖firstOnLine 0 y‖ ≤ (3/20 : ℝ)*axialCosineLoss y at hFirst
  have hN := mul_le_mul (gaussianCoefficient_norm_le_absBound z) hFirst (norm_nonneg _) (by
    unfold gaussianCoefficientAbsBound
    positivity)
  have hMain : ‖z.toComplex‖*‖firstOnLine 0 y‖ ≤
      (3/20 : ℝ)*(gaussianCoefficientAbsBound z : ℝ)*axialCosineLoss y := by
    calc
      _ ≤ _ := hN
      _ = _ := by ring
  by_cases h₁ : n = 1
  · simpa [horizontalEntryStencil,horizontalOffBound,n,z,hij,h₁,stencilEval_scale,
      horizontalFirstStencil_eval,norm_mul,Rat.cast_mul] using hMain
  by_cases hNeg : n = -1
  · simpa [horizontalEntryStencil,horizontalOffBound,n,z,hij,h₁,hNeg,stencilEval_scale,
      horizontalFirstStencil_eval,norm_mul,Complex.norm_conj,Rat.cast_mul] using hMain
  simp [horizontalEntryStencil,horizontalOffBound,n,hij,h₁,hNeg,stencilEval]

/-- Both horizontal direction indices have the source gap for the
literal matrix, uniformly in the physical point. -/
theorem retainedMatrixOnLine_horizontal_gap (y : Class43.TransverseCell) (u : RetainedRow → ℂ) :
    (∑ i : RetainedRow, (gap (i.1.castAdd 2) : ℝ)*‖u i‖^2) ≤
      (star u ⬝ᵥ (retainedMatrixOnLine 0 y *ᵥ u)).re := by
  let A : Matrix RetainedRow RetainedRow ℝ := fun i j =>
    (horizontalOffBound i j : ℝ)*axialCosineLoss y
  have hh := horizontalLoss_nonneg y
  apply weighted_complex_matrix_gap (retainedMatrixOnLine 0 y) A (fun _ => 1) _
    (fun _ => by norm_num)
  · intro i j
    exact mul_nonneg (by exact_mod_cast horizontalOffBound_nonneg i j) hh
  · intro i j
    simp only [A,horizontalOffBound_symm i j]
  · intro i
    simp [A,horizontalOffBound]
  · exact horizontalEntry_norm y
  · intro i
    obtain ⟨hConst,hSlope⟩ := horizontalOffBound_row i
    have hC : (gap (i.1.castAdd 2) : ℝ) ≤ (horizontalConstant i.1 : ℝ) := by exact_mod_cast hConst
    have hS : (∑ j : RetainedRow, (horizontalOffBound i j : ℝ)) ≤ (horizontalSlope i.1 : ℝ) := by
      exact_mod_cast hSlope
    simp only [A,mul_one,div_one,← Finset.sum_mul,horizontalDiag_eval,Complex.ofReal_re]
    exact add_le_add hC (mul_le_mul_of_nonneg_right hS hh)

end PeriodicAcoustic.Class59
