import PeriodicAcoustic.BoundaryBilateralShift
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic

/-! Compact self-adjoint spectral theory and parity give the negative
bilateral eigenvector used to normalize the Laurent pencil. -/

noncomputable section

open Module.End
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

open private reindexIsometry basis basis_repr from PeriodicAcoustic.BoundaryBilateralShift

theorem weightedShift_adjoint_isCompactOperator (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (hTail : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) :
    IsCompactOperator (weightedShift w M hM hw).adjoint := by
  let T := (reindexIsometry (Equiv.addRight (1 : ℤ))).toContinuousLinearMap
  let D := Class69.hilbertDiagonal basis w M hM hw
  have hAdj : (weightedShift w M hM hw).adjoint = D.comp T := by
    ext x n
    rw [weightedShift_adjoint_apply, ContinuousLinearMap.comp_apply]
    have h := Class69.hilbertDiagonal_coeff basis w M hM hw (T x) n
    have hTx : T x n = x (n+1) := rfl
    simpa only [basis_repr,hTx,D] using h.symm
  rw [hAdj]
  exact (Class69.hilbertDiagonal_isCompactOperator basis w M hM hw hTail).comp_clm T

private def parity (x : Seq) : Seq := mkSeq (fun n => (-1 : ℂ)^n*x n) (by
  apply (seqSummable x).congr
  intro n
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul])

private theorem parity_ne_zero {x : Seq} (hx : x ≠ 0) : parity x ≠ 0 := by
  intro h
  apply hx
  apply lp.ext
  funext n
  have h' := congrArg (fun x : Seq => x n) h
  simp only [parity, mkSeq_apply, lp.coeFn_zero, Pi.zero_apply] at h' ⊢
  exact (mul_eq_zero.mp h').resolve_left (zpow_ne_zero _ (by norm_num))

private theorem parity_sub_one (n : ℤ) : (-1 : ℂ)^(n-1) = -((-1 : ℂ)^n) := by
  rw [sub_eq_add_neg, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
  simp

private theorem parity_add_one (n : ℤ) : (-1 : ℂ)^(n+1) = -((-1 : ℂ)^n) := by
  rw [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
  simp

/-- The unscaled compact bilateral shift has a nonzero eigenvector at
a strictly negative real eigenvalue of `K+K*`. -/
theorem weightedShift_exists_negative_eigenvector (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : w 0 ≠ 0)
    (hTail : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ x : Seq, x ≠ 0 ∧ ∀ n : ℤ,
      (w (n-1) : ℂ)*x (n-1)+(w n : ℂ)*x (n+1) = -((ρ : ℂ)*x n) := by
  let K := weightedShift w M hM hw
  let J := K+K.adjoint
  have hJc : IsCompactOperator J :=
    (weightedShift_isCompactOperator w M hM hw hTail).add
      (weightedShift_adjoint_isCompactOperator w M hM hw hTail)
  have hJs : J.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (J x) y = inner ℂ x (J y)
    simp only [J, add_apply, inner_add_left, inner_add_right, K.adjoint_inner_left]
    rw [K.adjoint_inner_right]
    exact add_comm _ _
  have hCoord (f : Seq) (n : ℤ) : J f n = (w (n-1) : ℂ)*f (n-1)+(w n : ℂ)*f (n+1) := by
    simp only [J, K, add_apply, lp.coeFn_add, Pi.add_apply, weightedShift_apply,
      weightedShift_adjoint_apply]
  have hJn : J ≠ 0 := by
    intro h
    have h' := congrArg (fun T : Seq →L[ℂ] Seq => T (coordinate 0) 1) h
    have hw0 : (w 0 : ℂ) = 0 := by
      simpa [hCoord, coordinate, lp.single_apply] using h'
    exact h0 (Complex.ofReal_eq_zero.mp hw0)
  have hEig : ∃ μ : ℂ, HasEigenvalue J.toLinearMap μ ∧ μ ≠ 0 := by
    by_contra! h
    exact hJn ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hJc hJs).mp h)
  obtain ⟨μ,hμ,hμ0⟩ := hEig
  have hReal := Complex.conj_eq_iff_re.mp (hJs.conj_eigenvalue_eq_self hμ)
  have hRe0 : μ.re ≠ 0 := fun h => hμ0 (hReal.symm.trans (by simp [h]))
  have hVector : ∃ f, f ∈ eigenspace J.toLinearMap μ ∧ f ≠ 0 := by
    by_contra! h
    exact hμ ((Submodule.eq_bot_iff _).mpr h)
  obtain ⟨f,hf,hf0⟩ := hVector
  have hfEq : J f = (μ.re : ℂ) • f := by
    rw [hReal]
    exact mem_eigenspace_iff.mp hf
  have hfCoord (n : ℤ) : (w (n-1) : ℂ)*f (n-1)+(w n : ℂ)*f (n+1) = (μ.re : ℂ)*f n := by
    simpa only [hCoord, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun x : Seq => x n) hfEq
  rcases lt_or_gt_of_ne hRe0 with hneg | hpos
  · refine ⟨-μ.re,neg_pos.mpr hneg,f,hf0,?_⟩
    intro n
    rw [hfCoord, Complex.ofReal_neg, neg_mul, neg_neg]
  · refine ⟨μ.re,hpos,parity f,parity_ne_zero hf0,?_⟩
    intro n
    simp only [parity, mkSeq_apply, parity_sub_one, parity_add_one]
    linear_combination -((-1 : ℂ)^n)*hfCoord n


end PeriodicAcoustic.BoundaryBilateral
