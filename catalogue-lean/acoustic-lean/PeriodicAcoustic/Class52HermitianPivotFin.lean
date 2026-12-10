import PeriodicAcoustic.Class52HermitianPivot
import Mathlib.Logic.Equiv.Fin.Basic

/-! Hermitian pivot certification in the finite coordinates used by
an executable elimination and by the ordered comparison matrices. -/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Class52

private theorem ncard_eq_card_filter_univ {κ : Type*} [Fintype κ] (P : κ → Prop) [DecidablePred P] :
    {i | P i}.ncard = (Finset.univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext i
  simp

/-- Reindexing a finite Hermitian matrix preserves its eigenvalue
multiplicities for every real-valued spectral test. -/
theorem hermitian_submatrix_equiv_eigenvalue_count
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : κ ≃ ι)
    (P : ℝ → Prop) [DecidablePred P] :
    {i | P ((hA.submatrix e).eigenvalues i)}.ncard = {i | P (hA.eigenvalues i)}.ncard := by
  have hc : (A.submatrix e e).charpoly = A.charpoly := Matrix.charpoly_reindex e.symm A
  have hr := congrArg Polynomial.roots hc
  rw [(hA.submatrix e).roots_charpoly_eq_eigenvalues,hA.roots_charpoly_eq_eigenvalues] at hr
  have h := congrArg (Multiset.countP (fun z : ℂ => P z.re)) hr
  rw [ncard_eq_card_filter_univ,ncard_eq_card_filter_univ]
  have hReal (x : ℝ) : (RCLike.ofReal x : ℂ).re = x := Complex.ofReal_re x
  simpa only [Multiset.countP_map,Function.comp_apply,hReal,
    ← Finset.filter_val,Finset.card_def] using h

private theorem eigenvalues_ne_zero_iff_det_ne_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (∀ i, hA.eigenvalues i ≠ 0) ↔ A.det ≠ 0 := by
  rw [hA.det_eq_prod_eigenvalues,Finset.prod_ne_zero_iff]
  simp

/-- Reindexing preserves the absence of zero eigenvalues. -/
theorem hermitian_submatrix_equiv_eigenvalues_nonzero
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : κ ≃ ι) :
    (∀ i, (hA.submatrix e).eigenvalues i ≠ 0) ↔ ∀ i, hA.eigenvalues i ≠ 0 := by
  rw [eigenvalues_ne_zero_iff_det_ne_zero,eigenvalues_ne_zero_iff_det_ne_zero,
    Matrix.det_submatrix_equiv_self]

/-- Put the first coordinate of a finite executable matrix at the
distinguished `none` coordinate of the Schur-complement theorem. -/
def hermitianFinPivotMatrix {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℂ :=
  A.submatrix (finSuccEquiv n).symm (finSuccEquiv n).symm

def hermitianFinPivotValue {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : ℝ :=
  hermitianPivotValue (hermitianFinPivotMatrix A)

@[simp] theorem hermitianFinPivotValue_apply {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    hermitianFinPivotValue A = (A 0 0).re := rfl

def hermitianFinPivotRemainder {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  hermitianPivotRemainder (hermitianFinPivotMatrix A)

/-- Each executable successor index has the usual exact division-first
pivot update. -/
theorem hermitianFinPivotRemainder_apply {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i j : Fin n) :
    hermitianFinPivotRemainder A i j =
      A i.succ j.succ-(A i.succ 0/(hermitianFinPivotValue A : ℂ))*conj (A j.succ 0) := by
  simpa [hermitianFinPivotRemainder,hermitianFinPivotValue,hermitianFinPivotMatrix] using
    hermitianPivotRemainder_apply (hermitianFinPivotMatrix A) i j

theorem hermitianFinPivotRemainder_isHermitian {n : ℕ}
    {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ} (hA : A.IsHermitian) :
    (hermitianFinPivotRemainder A).IsHermitian :=
  hermitianPivotRemainder_isHermitian (hA.submatrix (finSuccEquiv n).symm)

/-- The first finite pivot contributes one direction of its sign.
The interval replay may apply this theorem recursively to its actual
successor-indexed Schur remainder. -/
theorem hermitianFinPivot_inertia {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ}
    (hA : A.IsHermitian) (hp : hermitianFinPivotValue A ≠ 0) :
    let hS := hermitianFinPivotRemainder_isHermitian hA
    {i | hA.eigenvalues i < 0}.ncard =
        (if hermitianFinPivotValue A < 0 then 1 else 0) + {i | hS.eigenvalues i < 0}.ncard ∧
    {i | 0 < hA.eigenvalues i}.ncard =
        (if 0 < hermitianFinPivotValue A then 1 else 0) + {i | 0 < hS.eigenvalues i}.ncard ∧
    ((∀ i, hA.eigenvalues i ≠ 0) ↔ ∀ i, hS.eigenvalues i ≠ 0) := by
  intro hS
  let e := (finSuccEquiv n).symm
  have hB : (hermitianFinPivotMatrix A).IsHermitian := hA.submatrix e
  obtain ⟨hn,hp',hz⟩ := hermitianPivot_inertia hB hp
  exact ⟨(hermitian_submatrix_equiv_eigenvalue_count hA e (fun t => t < 0)).symm.trans hn,
    (hermitian_submatrix_equiv_eigenvalue_count hA e (fun t => 0 < t)).symm.trans hp',
    (hermitian_submatrix_equiv_eigenvalues_nonzero hA e).symm.trans hz⟩

end PeriodicAcoustic.Class52
