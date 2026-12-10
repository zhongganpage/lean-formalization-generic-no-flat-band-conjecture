import PeriodicAcoustic.Class59LineMatrixBase
import PeriodicAcoustic.Class59LiteralPairCaps

/-! Literal vertical and oblique line gaps from symmetric absolute
Fourier coefficients and positive rational row weights. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class59

private def keptAbsCoefficient (k : Fin 5) (q : TransverseMode) (i j : RetainedRow) : ℚ :=
  if lineKeeps k q then gaussianCoefficientAbsBound (retainedSignedCoefficient q i j) else 0

private def lineEntryAbsMass (k : Fin 5) (i j : RetainedRow) : ℚ :=
  ∑ q ∈ retainedTransverseSupport, keptAbsCoefficient k q i j

private def lineOffDiagonalCap (k : Fin 5) (i j : RetainedRow) : ℚ :=
  if i = j then 0 else max (lineEntryAbsMass k i j) (lineEntryAbsMass k j i)

private def lineDiagFloor (k : Fin 5) (i : RetainedRow) : ℚ :=
  (retainedSignedCoefficient 0 i i).re -
    ∑ q ∈ retainedTransverseSupport.erase 0, keptAbsCoefficient k q i i

/-- The vertical line uses weighted row sums. The oblique lines admit
the unweighted estimate with all row weights equal to one. -/
private def lineRowWeight (k : Fin 5) (i : RetainedRow) : ℚ :=
  if k = 4 then ![1,5692/10000,5287/10000,4543/10000] i.1 else 1

private theorem lineRowWeight_pos (k : Fin 5) (i : RetainedRow) : 0 < lineRowWeight k i := by
  have h : ∀ (k : Fin 5) (i : RetainedRow), 0 < lineRowWeight k i := by decide +kernel
  exact h k i

set_option maxHeartbeats 4000000 in
private theorem nonhorizontalRow_certificate (k : Fin 5) (i : RetainedRow)
    (h₀ : k ≠ 0) (h₁ : k ≠ 1) :
    (∑ j : RetainedRow, lineOffDiagonalCap k i j*lineRowWeight k j) ≤
      (lineDiagFloor k i-gap (i.1.castAdd 2))*lineRowWeight k i := by
  revert h₀ h₁
  rcases i with ⟨i,s⟩
  fin_cases k <;> fin_cases i <;> cases s <;> decide +kernel

private theorem keptAbsCoefficient_nonneg (k : Fin 5) (q : TransverseMode) (i j : RetainedRow) :
    0 ≤ keptAbsCoefficient k q i j := by
  unfold keptAbsCoefficient gaussianCoefficientAbsBound
  split
  · positivity
  · exact le_rfl

private theorem lineOffDiagonalCap_symm (k : Fin 5) (i j : RetainedRow) :
    lineOffDiagonalCap k i j = lineOffDiagonalCap k j i := by
  by_cases h : i = j
  · subst j
    rfl
  · simp only [lineOffDiagonalCap, ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact max_comm _ _

private theorem lineOffDiagonalCap_nonneg (k : Fin 5) (i j : RetainedRow) :
    0 ≤ lineOffDiagonalCap k i j := by
  unfold lineOffDiagonalCap
  split
  · exact le_rfl
  · exact (Finset.sum_nonneg fun q _ => keptAbsCoefficient_nonneg k q i j).trans (le_max_left _ _)

private theorem lineCoefficientTerm_norm (k : Fin 5) (y : Class43.TransverseCell)
    (q : TransverseMode) (i j : RetainedRow) :
    ‖if lineKeeps k q then retainedComplexCoefficient q i j*mFourier q y else 0‖ ≤
      (keptAbsCoefficient k q i j : ℝ) := by
  unfold keptAbsCoefficient
  split
  · change ‖(retainedSignedCoefficient q i j).toComplex*mFourier q y‖ ≤ _
    rw [norm_mul, transverseCharacter_norm, mul_one]
    exact gaussianCoefficient_norm_le_absBound _
  · simp

private theorem retainedMatrixOnLine_norm_le (k : Fin 5) (y : Class43.TransverseCell)
    (i j : RetainedRow) (h : i ≠ j) : ‖retainedMatrixOnLine k y i j‖ ≤ (lineOffDiagonalCap k i j : ℝ) := by
  rw [lineOffDiagonalCap, ite_eq_right h]
  have hBound : ‖retainedMatrixOnLine k y i j‖ ≤ (lineEntryAbsMass k i j : ℝ) := by
    unfold retainedMatrixOnLine lineEntryAbsMass
    rw [Rat.cast_sum]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun q _ => lineCoefficientTerm_norm k y q i j)
  exact hBound.trans (by exact_mod_cast le_max_left (lineEntryAbsMass k i j) (lineEntryAbsMass k j i))

private theorem retainedMatrixOnLine_diag_lower (k : Fin 5) (y : Class43.TransverseCell) (i : RetainedRow) :
    (lineDiagFloor k i : ℝ) ≤ (retainedMatrixOnLine k y i i).re := by
  classical
  let f (q : TransverseMode) := if lineKeeps k q then retainedComplexCoefficient q i i*mFourier q y else 0
  have h0 : (0 : TransverseMode) ∈ retainedTransverseSupport := by
    unfold retainedTransverseSupport
    exact Finset.mem_insert_self _ _
  have hConst : f 0 = (retainedSignedCoefficient 0 i i).toComplex := by
    have hz : lineKeeps k 0 := by simp [lineKeeps]
    simp only [f,hz,ite_true,mFourier_zero,ContinuousMap.one_apply,mul_one]
    rfl
  have hDecomp : retainedMatrixOnLine k y i i = f 0 + ∑ q ∈ retainedTransverseSupport.erase 0, f q := by
    rw [add_comm,Finset.sum_erase_add _ _ h0]
    rfl
  rw [hDecomp, hConst, Complex.add_re, GaussianRat.toComplex_eq, Complex.re_sum]
  unfold lineDiagFloor
  rw [Rat.cast_sub,Rat.cast_sum]
  have h (q : TransverseMode) : -((keptAbsCoefficient k q i i : ℚ) : ℝ) ≤ (f q).re := by
    have hN := lineCoefficientTerm_norm k y q i i
    have hR := (abs_le.mp (Complex.abs_re_le_norm (f q))).1
    exact (neg_le_neg hN).trans hR
  have hSum := Finset.sum_le_sum (s := retainedTransverseSupport.erase 0) (fun q _ => h q)
  rw [Finset.sum_neg_distrib] at hSum
  linarith only [hSum]

private theorem nonhorizontal_weighted_gap (k : Fin 5) (h₀ : k ≠ 0) (h₁ : k ≠ 1)
    (M : Matrix RetainedRow RetainedRow ℂ)
    (hOff : ∀ i j, i ≠ j → ‖M i j‖ ≤ (lineOffDiagonalCap k i j : ℝ))
    (hDiag : ∀ i, (lineDiagFloor k i : ℝ) ≤ (M i i).re) (u : RetainedRow → ℂ) :
    (∑ i : RetainedRow, (gap (i.1.castAdd 2) : ℝ)*‖u i‖^2) ≤
      (star u ⬝ᵥ (M *ᵥ u)).re := by
  let A : Matrix RetainedRow RetainedRow ℝ := fun i j => lineOffDiagonalCap k i j
  let x : RetainedRow → ℝ := fun i => lineRowWeight k i
  have hx (i : RetainedRow) : 0 < x i := by
    change 0 < (lineRowWeight k i : ℝ)
    exact_mod_cast lineRowWeight_pos k i
  apply weighted_complex_matrix_gap M A x _ hx
  · intro i j
    change 0 ≤ (lineOffDiagonalCap k i j : ℝ)
    exact_mod_cast lineOffDiagonalCap_nonneg k i j
  · intro i j
    exact congrArg Rat.cast (lineOffDiagonalCap_symm k i j)
  · intro i
    simp [A,lineOffDiagonalCap]
  · exact hOff
  · intro i
    have hc : (∑ j : RetainedRow, (lineOffDiagonalCap k i j : ℝ)*(lineRowWeight k j : ℝ)) ≤
        ((lineDiagFloor k i : ℝ)-(gap (i.1.castAdd 2) : ℝ))*(lineRowWeight k i : ℝ) := by
      exact_mod_cast nonhorizontalRow_certificate k i h₀ h₁
    have hb : (∑ j, A i j*x j)/x i ≤ (lineDiagFloor k i : ℝ)-(gap (i.1.castAdd 2) : ℝ) :=
      (div_le_iff₀ (hx i)).mpr hc
    exact (by linarith only [hb] :
      (gap (i.1.castAdd 2) : ℝ)+(∑ j, A i j*x j)/x i ≤ (lineDiagFloor k i : ℝ)).trans (hDiag i)

/-- The actual pointwise vertical and oblique line matrices dominate
the four source gap weights on both reflected axial sides. -/
theorem retainedMatrixOnLine_nonhorizontal_gap (k : Fin 5) (h₀ : k ≠ 0) (h₁ : k ≠ 1)
    (y : Class43.TransverseCell) (u : RetainedRow → ℂ) :
    (∑ i : RetainedRow, (gap (i.1.castAdd 2) : ℝ)*‖u i‖^2) ≤
      (star u ⬝ᵥ (retainedMatrixOnLine k y *ᵥ u)).re :=
  nonhorizontal_weighted_gap k h₀ h₁ _ (retainedMatrixOnLine_norm_le k y)
    (retainedMatrixOnLine_diag_lower k y) u

/-- Keeping the zero Fourier term alone has the same literal gap. -/
theorem retainedMeanMatrix_gap (u : RetainedRow → ℂ) :
    (∑ i : RetainedRow, (gap (i.1.castAdd 2) : ℝ)*‖u i‖^2) ≤
      (star u ⬝ᵥ (retainedComplexCoefficient 0 *ᵥ u)).re := by
  apply nonhorizontal_weighted_gap 2 (by decide) (by decide)
  · intro i j hij
    have h0 : (0 : TransverseMode) ∈ retainedTransverseSupport := by
      unfold retainedTransverseSupport
      exact Finset.mem_insert_self _ _
    have h := Finset.single_le_sum
      (f := fun q => keptAbsCoefficient 2 q i j)
      (fun q _ => keptAbsCoefficient_nonneg 2 q i j) h0
    have hKeep : lineKeeps 2 0 := by simp [lineKeeps]
    rw [keptAbsCoefficient, ite_eq_left hKeep] at h
    have hR : (gaussianCoefficientAbsBound (retainedSignedCoefficient 0 i j) : ℝ) ≤
        (lineOffDiagonalCap 2 i j : ℝ) := by
      have hQ : gaussianCoefficientAbsBound (retainedSignedCoefficient 0 i j) ≤
          lineOffDiagonalCap 2 i j := by
        rw [lineOffDiagonalCap, ite_eq_right hij]
        exact h.trans (le_max_left _ _)
      exact_mod_cast hQ
    exact (gaussianCoefficient_norm_le_absBound _).trans hR
  · intro i
    change (lineDiagFloor 2 i : ℝ) ≤ (retainedSignedCoefficient 0 i i).toComplex.re
    rw [GaussianRat.toComplex_eq]
    change (lineDiagFloor 2 i : ℝ) ≤ ((retainedSignedCoefficient 0 i i).re : ℝ)
    have hQ : lineDiagFloor 2 i ≤ (retainedSignedCoefficient 0 i i).re :=
      sub_le_self _ (Finset.sum_nonneg fun q _ => keptAbsCoefficient_nonneg 2 q i i)
    exact_mod_cast hQ

end PeriodicAcoustic.Class59
