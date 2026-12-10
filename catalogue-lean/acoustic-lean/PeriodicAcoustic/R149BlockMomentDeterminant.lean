import PeriodicAcoustic.R149SchurResolventMoments
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The literal Schur determinant and its reciprocal-parameter moments. -/

noncomputable section

open Filter Set Matrix
open scoped Topology Matrix.Norms.Operator Matrix ComplexConjugate

namespace PeriodicAcoustic.Remark149

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Row (n : ℕ) := Matrix (Fin 1) (Fin n) ℂ
abbrev Col (n : ℕ) := Matrix (Fin n) (Fin 1) ℂ

def rowContraction {n : ℕ} (H : Row n) (X : Col n) : Square n →L[ℝ] ℂ :=
  (show Square n →ₗ[ℂ] ℂ from
    { toFun := fun Z => (H*Z*X) 0 0
      map_add' := fun U V => by rw [Matrix.mul_add, Matrix.add_mul]; rfl
      map_smul' := fun c U => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
    }).toContinuousLinearMap.restrictScalars ℝ

theorem rowContraction_apply {n : ℕ} (H : Row n) (X : Col n) (Z : Square n) :
    rowContraction H X Z = (H*Z*X) 0 0 := rfl

private def lowerBlock {n : ℕ} (J S : Square n) (r : ℝ) : Square n :=
  (r : ℂ) • J + J*S

def momentPencil {n : ℕ} (J S : Square n) (H : Row n) (X : Col n) (c : ℂ) (r : ℝ) :
    Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (Matrix.of (fun _ _ => c)) H (J*X) (lowerBlock J S r)

private theorem isUnit_resolvent_near_zero {n : ℕ} (S : Square n) :
    ∀ᶠ t : ℝ in 𝓝 0, IsUnit (1-t • S) := by
  have hC : ContinuousAt (fun t : ℝ => (1 : Square n) - t • S) 0 := by fun_prop
  have h0 : IsUnit ((1 : Square n) - (0 : ℝ) • S) := by simp
  exact hC.tendsto.eventually (Units.isOpen.mem_nhds h0)

private theorem lowerBlock_factor {n : ℕ} (J S : Square n) {t : ℝ} (ht : t ≠ 0) :
    lowerBlock J S (-t⁻¹) = ((-t⁻¹ : ℝ) : ℂ) • (J * (1-t • S)) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), mul_sub, mul_one, mul_smul_comm,
    smul_sub, smul_smul]
  simp [lowerBlock, htC]

/-- At reciprocal parameter t=-1/r the scalar Schur complement is exactly
c+t·H(I−tS)⁻¹X. The lower block is invertible on this chart. -/
theorem momentPencil_det_zero_at_reciprocal {n : ℕ} (J S : Square n) (H : Row n) (X : Col n)
    (c : ℂ) (hJ : IsUnit J) {t : ℝ} (ht : t ≠ 0) (hM : IsUnit (1-t • S)) :
    (momentPencil J S H X c (-t⁻¹)).det = 0 ↔
      c + (t : ℂ) * scalarResolvent S (rowContraction H X) t = 0 := by
  let M : Square n := 1-t • S
  let D : Square n := lowerBlock J S (-t⁻¹)
  let Y : Col n := (-(t : ℂ)) • (M⁻¹*X)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hDfac : D = ((-t⁻¹ : ℝ) : ℂ) • (J*M) := lowerBlock_factor J S ht
  have hD : IsUnit D := by
    rw [hDfac, Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr (by simp [htC])).map (algebraMap ℂ (Square n))).mul (hJ.mul hM)
  let hDI := hD.invertible
  have hdetM := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hDY : D*Y = J*X := by
    have hcancel : ((-t⁻¹ : ℝ) : ℂ) * -(t : ℂ) = 1 := by simp [htC]
    change D * (-(t : ℂ) • (M⁻¹*X)) = J*X
    rw [hDfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcancel, one_smul,
      Matrix.mul_assoc J M, Matrix.mul_nonsing_inv_cancel_left M X hdetM]
  have hInv : ⅟D * (J*X) = Y := by
    rw [← hDY, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
  have hdetD : D.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det D).mp hD).ne_zero
  change (Matrix.fromBlocks (Matrix.of (fun _ _ => c)) H (J*X) D).det = 0 ↔ _
  rw [Matrix.det_fromBlocks₂₂, mul_eq_zero, or_iff_right_of_imp (fun h => (hdetD h).elim),
    Matrix.mul_assoc, hInv, Matrix.det_eq_elem_of_subsingleton _ 0]
  change c - (H*Y) 0 0 = 0 ↔ _
  simp [Y, Matrix.mul_smul, scalarResolvent, Matrix.nonsing_inv_eq_ringInverse, M, sub_eq_add_neg]
  rw [← Matrix.mul_assoc]
  rfl

private theorem momentPencil_det_analytic {n : ℕ} (J S : Square n) (H : Row n) (X : Col n) (c : ℂ) :
    AnalyticOnNhd ℝ (fun r : ℝ => (momentPencil J S H X c r).det) univ := by
  intro r hr
  have hEnt (i j : Fin 1 ⊕ Fin n) :
      AnalyticAt ℝ (fun r : ℝ => momentPencil J S H X c r i j) r := by
    cases i <;> cases j
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact ((Complex.ofRealCLM.analyticAt r).mul analyticAt_const).add analyticAt_const
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hEnt (σ i) i))

/-- The full affine determinant vanishes identically in the real parameter
exactly when the scalar entry and every resolvent moment vanish. -/
theorem momentPencil_det_identically_zero_iff {n : ℕ} (J S : Square n) (H : Row n) (X : Col n)
    (c : ℂ) (hJ : IsUnit J) :
    (∀ r : ℝ, (momentPencil J S H X c r).det = 0) ↔
      c = 0 ∧ ∀ j, rowContraction H X (S^j) = 0 := by
  refine Iff.trans ?_ (schur_scalar_zero_germ_iff S (rowContraction H X) c)
  have hU := isUnit_resolvent_near_zero S
  have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := by
    change ({0} : Set ℝ)ᶜ ∈ 𝓝[({0} : Set ℝ)ᶜ] 0
    exact self_mem_nhdsWithin
  constructor
  · intro h
    filter_upwards [nhdsWithin_le_nhds hU, hne] with t hMt ht
    exact (momentPencil_det_zero_at_reciprocal J S H X c hJ ht hMt).mp (h _)
  · intro hG
    have hrec : Tendsto (fun r : ℝ => -r⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      show -r⁻¹ ≠ 0
      exact neg_ne_zero.mpr (inv_ne_zero hr.ne')
    have htail : ∀ᶠ r : ℝ in atTop, (momentPencil J S H X c r).det = 0 := by
      filter_upwards [hrec.eventually hG, hrec.eventually (nhdsWithin_le_nhds hU),
        hrec.eventually hne] with r hgr hmr hnr
      simpa using (momentPencil_det_zero_at_reciprocal J S H X c hJ hnr hmr).mpr hgr
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 htail
    have hl : (fun r : ℝ => (momentPencil J S H X c r).det) =ᶠ[𝓝 (r₀+1)] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds (show r₀ < r₀+1 by linarith)] with r hr
      exact hr₀ r hr.le
    have ha := (momentPencil_det_analytic J S H X c).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (mem_univ (r₀+1)) hl
    exact fun r => ha (mem_univ r)

theorem conjugate_row_of_column {n : ℕ} (J : Square n) (hJ : Matrix.IsHermitian J) (X : Col n) :
    (J*X)ᴴ = Xᴴ*J := by rw [conjTranspose_mul, hJ.eq]

end PeriodicAcoustic.Remark149
