import PeriodicAcoustic.Class52HermitianPivotFin
import PeriodicAcoustic.Class52IntervalReplay

/-! Every successful interval replay proves the inertia of the
original exact Hermitian matrix, including absence of a zero eigenvalue. -/

noncomputable section

open Matrix
open scoped Matrix ComplexConjugate

namespace PeriodicAcoustic.Class52.IntervalReplay

/-- The active exact square block, starting at the next pivot. -/
def activeReplayMatrix (k m : ℕ) (A : ℕ → ℕ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => A (k+i.val) (k+j.val)

private theorem activeReplayMatrix_remainder (k m : ℕ) (A : ℕ → ℕ → ℂ) :
    hermitianFinPivotRemainder (activeReplayMatrix k (m+1) A) =
      activeReplayMatrix (k+1) m (exactStep A k) := by
  ext i j
  rw [hermitianFinPivotRemainder_apply,hermitianFinPivotValue_apply]
  have hi : k+i.succ.val = k+1+i.val := by simp only [Fin.val_succ]; omega
  have hj : k+j.succ.val = k+1+j.val := by simp only [Fin.val_succ]; omega
  simp only [activeReplayMatrix,exactStep,Fin.val_zero,add_zero,hi,hj]

private theorem eigenvalue_certificate_congr {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A B : Matrix κ κ ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (K : ℕ) :
    ({i | hA.eigenvalues i < 0}.ncard = K ∧ ∀ i, hA.eigenvalues i ≠ 0) ↔
      ({i | hB.eigenvalues i < 0}.ncard = K ∧ ∀ i, hB.eigenvalues i ≠ 0) := by
  subst B
  rfl

private theorem negativeCount_cons (p : DyadicInterval) (tail : List DyadicInterval) :
    negativeCount (p::tail) = (if p.hi < 0 then 1 else 0)+negativeCount tail := by
  by_cases h : p.hi < 0 <;> simp [negativeCount,h,Nat.add_comm]

/-- Certified pivot signs count all negative eigenvalues of the active
exact Hermitian block and exclude zero eigenvalues. -/
theorem ExactReplay.inertia {n k : ℕ} {A : ℕ → ℕ → ℂ} {pivots : List DyadicInterval}
    (hReplay : ExactReplay n k A pivots) :
    ∀ m : ℕ, k+m = n → ∀ hA : (activeReplayMatrix k m A).IsHermitian,
      {i | hA.eigenvalues i < 0}.ncard = negativeCount pivots ∧ ∀ i, hA.eigenvalues i ≠ 0 := by
  induction hReplay with
  | @done k A hk =>
    intro m hm hA
    obtain rfl : m = 0 := by omega
    have hEmpty : {i : Fin 0 | hA.eigenvalues i < 0} = ∅ := by
      ext i
      exact Fin.elim0 i
    exact ⟨by simp [hEmpty,negativeCount],fun i => Fin.elim0 i⟩
  | @next k A p tail hk hp hs ht ih =>
    intro m hm hA
    cases m with
    | zero => omega
    | succ m =>
      let M := activeReplayMatrix k (m+1) A
      have hpVal : hermitianFinPivotValue M = (A k k).re := by
        simp only [hermitianFinPivotValue_apply,M,activeReplayMatrix,Fin.val_zero,add_zero]
      have hp₀ : hermitianFinPivotValue M ≠ 0 := by
        rw [hpVal]
        exact DyadicInterval.ne_zero_of_contains_of_sign hp hs
      have hSign : (if hermitianFinPivotValue M < 0 then 1 else 0) = (if p.hi < 0 then 1 else 0) := by
        rw [hpVal]
        by_cases h : p.hi < 0
        · have hneg := DyadicInterval.neg_of_contains_of_hi_neg hp h
          simp [h,hneg]
        · have hpos := DyadicInterval.pos_of_contains_of_lo_pos hp (hs.resolve_right h)
          simp [h,hpos.not_gt]
      let hS := hermitianFinPivotRemainder_isHermitian hA
      have hRem := activeReplayMatrix_remainder k m A
      have hNext : (activeReplayMatrix (k+1) m (exactStep A k)).IsHermitian := hRem ▸ hS
      have hTail := ih m (by omega) hNext
      have hTail' := (eigenvalue_certificate_congr hRem hS hNext (negativeCount tail)).mpr hTail
      obtain ⟨hn,_,hz⟩ := hermitianFinPivot_inertia hA hp₀
      refine ⟨?_,hz.mpr hTail'.2⟩
      calc
        _ = (if hermitianFinPivotValue M < 0 then 1 else 0)+{i | hS.eigenvalues i < 0}.ncard := hn
        _ = _ := by rw [hSign,hTail'.1,negativeCount_cons]

/-- The exact replay theorem for an original matrix indexed by
`Fin n`, given the natural-index entry representation used by replay. -/
theorem ExactReplay.inertia_fin {n : ℕ} {A : ℕ → ℕ → ℂ} {pivots : List DyadicInterval}
    (hReplay : ExactReplay n 0 A pivots) {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hEntry : ∀ i j : Fin n, A i.val j.val = M i j) :
    {i | hM.eigenvalues i < 0}.ncard = negativeCount pivots ∧ ∀ i, hM.eigenvalues i ≠ 0 := by
  have h : activeReplayMatrix 0 n A = M := by
    ext i j
    simpa only [activeReplayMatrix,zero_add] using hEntry i j
  have hA : (activeReplayMatrix 0 n A).IsHermitian := h.symm ▸ hM
  exact (eigenvalue_certificate_congr h hA hM (negativeCount pivots)).mp
    (hReplay.inertia n (zero_add n) hA)

/-- Successful sparse interval replay certifies the negative count and
rules out zero eigenvalues of the supplied original finite matrix. -/
theorem replay_inertia_of_finEntries {n : ℕ} {S : LowerTriangle} {A : ℕ → ℕ → ℂ}
    {pivots : List DyadicInterval} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hEntry : ∀ i j : Fin n, A i.val j.val = M i j) (hEnclose : Encloses n 0 S A)
    (hReplay : replay n S = .ok pivots) :
    {i | hM.eigenvalues i < 0}.ncard = negativeCount pivots ∧ ∀ i, hM.eigenvalues i ≠ 0 := by
  have hDiag (i : ℕ) (hi : i < n) : (A i i).im = 0 := by
    let j : Fin n := ⟨i,hi⟩
    have he : A i i = M j j := hEntry j j
    have h := congrArg Complex.im (hM.apply j j)
    change (conj (M j j)).im = (M j j).im at h
    rw [Complex.conj_im] at h
    rw [he]
    linarith
  exact (replay_sound hEnclose hDiag hReplay).inertia_fin hM hEntry

/-- Reindexing a Hermitian comparison into the executable pivot order
preserves the inertia certificate returned by a successful replay. -/
theorem replay_inertia_of_reindex {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : LowerTriangle} {A : ℕ → ℕ → ℂ} {pivots : List DyadicInterval}
    {M : Matrix κ κ ℂ} (hM : M.IsHermitian) (e : Fin n ≃ κ)
    (hEntry : ∀ i j : Fin n, A i.val j.val = M (e i) (e j)) (hEnclose : Encloses n 0 S A)
    (hReplay : replay n S = .ok pivots) :
    {i | hM.eigenvalues i < 0}.ncard = negativeCount pivots ∧ ∀ i, hM.eigenvalues i ≠ 0 := by
  obtain ⟨hNeg,hNz⟩ := replay_inertia_of_finEntries (hM.submatrix e) hEntry hEnclose hReplay
  exact ⟨(hermitian_submatrix_equiv_eigenvalue_count hM e (fun x => x < 0)).symm.trans hNeg,
    (hermitian_submatrix_equiv_eigenvalues_nonzero hM e).mp hNz⟩

end PeriodicAcoustic.Class52.IntervalReplay
