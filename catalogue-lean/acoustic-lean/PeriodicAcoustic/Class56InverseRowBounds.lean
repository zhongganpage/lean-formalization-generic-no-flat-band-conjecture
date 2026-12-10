import PeriodicAcoustic.Class56ExplicitBridge
import PeriodicAcoustic.Class37DiagonalResidual

/-! The stated signed estimate gives the actual six- and ten-row inverse
norms. The forced diagonal equation then gives the shell tails. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class43

attribute [local instance] circleHaarMeasureSpace

section SignedInverse

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The two source signed row bounds, tested using the same forcing,
yield the actual compressed inverse bounds 5 and 10. -/
theorem referenceInverse_row_norms
    (D : formGraph 0 ≃L[ℂ] formGraph 0)
    (S : formGraph 0 →L[ℂ] formGraph 0)
    (P : CellL2 →L[ℂ] F) (P₁ : CellL2 →L[ℂ] G)
    (hSign : ∀ u, ‖P (formGraphValue 0 (S u))‖ ≤ ‖P (formGraphValue 0 u)‖)
    (hSix : ∀ u, (1/5)*‖P (formGraphValue 0 u)‖^2 ≤ (inner ℂ (S u) (D u)).im)
    (hTen : ∀ u, (1/20)*‖P₁ (formGraphValue 0 u)‖^2 ≤ (inner ℂ (S u) (D u)).im) :
    let R := valueSpaceReferenceInverse D (formGraphValue 0)
    ‖P.comp (R.comp P.adjoint)‖ ≤ 5 ∧ ‖P₁.comp (R.comp P.adjoint)‖ ≤ 10 := by
  let V := formGraphValue 0
  let Y := D.symm.toContinuousLinearMap.comp (V.adjoint.comp P.adjoint)
  have hForce (f : F) : (inner ℂ (S (Y f)) (D (Y f))).im ≤ ‖P (V (Y f))‖*‖f‖ := by
    have hD : D (Y f) = V.adjoint (P.adjoint f) := D.apply_symm_apply _
    rw [hD,ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
    exact (Complex.im_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hSign (Y f)) (norm_nonneg _)))
  have h5 (f : F) : ‖P (V (Y f))‖ ≤ 5*‖f‖ := by
    by_cases hz : P (V (Y f)) = 0
    · rw [hz,norm_zero]
      positivity
    · have hp := norm_pos_iff.mpr hz
      have h := (hSix (Y f)).trans (hForce f)
      apply (mul_le_mul_iff_right₀ hp).mp
      nlinarith only [h]
  have h10 (f : F) : ‖P₁ (V (Y f))‖ ≤ 10*‖f‖ := by
    have h := (hTen (Y f)).trans ((hForce f).trans (mul_le_mul_of_nonneg_right (h5 f) (norm_nonneg _)))
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [h]
  dsimp only
  constructor
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h5
  · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) h10

end SignedInverse

section DiagonalEquation

variable {ι F G : Type*} [DecidableEq ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

omit [CompleteSpace F] in
/-- The exact diagonal row equation gives the source left shell tail
using the rectangular row bound and the ten-row inverse estimate. -/
theorem referenceInverse_shell_tail_left
    (b : HilbertBasis ι ℂ F) (U : Finset ι) (gap : ι → ℝ)
    (C χ : F →L[ℂ] F) (Y : F →L[ℂ] G) (B : G →L[ℂ] F)
    (hχ : ∀ u n, b.repr (χ u) n = if n ∈ U then b.repr u n else 0)
    (hB : ‖B‖ ≤ 30) (hY : ‖Y‖ ≤ 10)
    (hGap : ∀ n ∉ U, shellHalfWidth ≤ |gap n|)
    (hRow : ∀ f n, (gap n:ℂ)*b.repr (C f) n = b.repr (f-B (Y f)) n) :
    ‖(1-χ)*C‖ ≤ 301/shellHalfWidth := by
  classical
  have hW : 0 < shellHalfWidth := by norm_num [shellHalfWidth]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  let x := ((1-χ)*C) f
  let y := f-B (Y f)
  have hx (n : ι) : b.repr x n = if n ∈ U then 0 else b.repr (C f) n := by
    change b.repr (C f-χ (C f)) n = _
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,hχ]
    split_ifs <;> simp
  have hxy : shellHalfWidth*‖x‖ ≤ ‖y‖ := by
    have hBound : ‖(shellHalfWidth:ℂ) • b.repr x‖ ≤ ‖b.repr y‖ := by
      apply lp.norm_mono (by norm_num)
      intro n
      simp only [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hW,hx]
      by_cases hn : n ∈ U
      · simp [hn]
      · rw [ite_eq_right hn]
        have hh := congrArg norm (hRow f n)
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hh
        exact (mul_le_mul_of_nonneg_right (hGap n hn) (norm_nonneg _)).trans hh.le
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hW,
      LinearIsometryEquiv.norm_map] using hBound
  have hYf : ‖Y f‖ ≤ 10*‖f‖ := (Y.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have hBYf : ‖B (Y f)‖ ≤ 30*(10*‖f‖) :=
    (B.le_opNorm _).trans (mul_le_mul hB hYf (norm_nonneg _) (by norm_num))
  have hNorm : ‖y‖ ≤ 301*‖f‖ := by
    have h := norm_sub_le f (B (Y f))
    change ‖y‖ ≤ ‖f‖+‖B (Y f)‖ at h
    linarith only [h,hBYf]
  change ‖x‖ ≤ 301/shellHalfWidth*‖f‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hW).mpr
  simpa only [mul_comm ‖x‖] using hxy.trans hNorm

/-- Apply the same left-tail estimate to the adjoint row equation to
obtain the right tail of the original compressed inverse. -/
theorem referenceInverse_shell_tail_right_of_adjoint
    (C χ : F →L[ℂ] F) (hχ : χ.adjoint = χ)
    (h : ‖(1-χ)*C.adjoint‖ ≤ 301/shellHalfWidth) :
    ‖C*(1-χ)‖ ≤ 301/shellHalfWidth := by
  calc
    _ = ‖(C*(1-χ)).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = ‖(1-χ)*C.adjoint‖ := by
      change ‖(C.comp (1-χ)).adjoint‖ = ‖(1-χ).comp C.adjoint‖
      rw [ContinuousLinearMap.adjoint_comp,map_sub,ContinuousLinearMap.adjoint_one,hχ]
    _ ≤ _ := h

end DiagonalEquation

end PeriodicAcoustic.Class56
