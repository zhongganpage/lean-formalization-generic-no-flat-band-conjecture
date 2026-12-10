import PeriodicAcoustic.Class63ComplexDyadic208
import PeriodicAcoustic.Class52IntervalReplayInertia

/-! Sound division-first interval LDL replay on the Class 63 source grid. -/

namespace PeriodicAcoustic.Class63.Dyadic208

open Class52 Class52.IntervalReplay

noncomputable def Encloses208 (n k : ℕ) (S : LowerTriangle) (A : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < n → RectContains (lookup S i j) (A i j)

private def activeColumn (n k : ℕ) (S : LowerTriangle) : List ℕ :=
  (List.range' (k+1) (n-(k+1))).filter fun i => decide (lookup S i k ≠ zeroRect)

private theorem mem_activeColumn (n k : ℕ) (S : LowerTriangle) {i : ℕ} (hki : k < i) (hi : i < n) :
    i ∈ activeColumn n k S ↔ lookup S i k ≠ zeroRect := by
  have hm : i ∈ List.range' (k+1) (n-(k+1)) := by
    rw [List.mem_range']
    exact ⟨i-(k+1),by omega,by omega⟩
  simp [activeColumn,hm]

private def overwrite (S : LowerTriangle) (q : ℕ × ℕ) (z : DyadicComplexRect) : LowerTriangle :=
  if z = zeroRect then S.erase q else S.insert q z

private theorem lookup_overwrite (S : LowerTriangle) (q : ℕ × ℕ) (z : DyadicComplexRect) (i j : ℕ) :
    lookup (overwrite S q z) i j = if (i,j) = q then z else lookup S i j := by
  by_cases h : (i,j) = q
  · subst q
    by_cases hz : z = zeroRect <;> simp [overwrite,lookup,hz]
  · have h' : q ≠ (i,j) := fun he => h he.symm
    by_cases hz : z = zeroRect <;>
      simp [overwrite,lookup,h,h',hz,Std.HashMap.getD_insert,Std.HashMap.getD_erase]

private theorem lookup_foldOverwrites (pairs : List (ℕ × ℕ)) (value : ℕ × ℕ → DyadicComplexRect)
    (S : LowerTriangle) (i j : ℕ) :
    lookup (pairs.foldl (fun acc q => overwrite acc q (value q)) S) i j =
      if (i,j) ∈ pairs then value (i,j) else lookup S i j := by
  induction pairs generalizing S with
  | nil => simp
  | cons q rest ih =>
    rw [List.foldl_cons,ih,lookup_overwrite]
    by_cases hr : (i,j) ∈ rest <;> by_cases hq : (i,j) = q <;> simp [hr,hq]

private def correctedEntry (S : LowerTriangle) (k i j : ℕ) : DyadicComplexRect :=
  let z := schurUpdate (lookup S i j) (lookup S i k) (lookup S j k) (lookup S k k).re
  if i = j then realDiagonal z else z

def step208 (n k : ℕ) (S : LowerTriangle) : LowerTriangle :=
  let col := activeColumn n k S
  let pairs := (col.product col).filter fun p => decide (p.2 ≤ p.1)
  pairs.foldl (fun acc q => overwrite acc q (correctedEntry S k q.1 q.2)) S

theorem lookup_step208 (n k : ℕ) (S : LowerTriangle) {i j : ℕ}
    (hkj : k < j) (hji : j ≤ i) (hi : i < n) :
    lookup (step208 n k S) i j =
      if lookup S i k = zeroRect ∨ lookup S j k = zeroRect then lookup S i j else correctedEntry S k i j := by
  simp only [step208,lookup_foldOverwrites,List.mem_filter,decide_eq_true_eq,hji,and_true]
  have hProd : (i,j) ∈ (activeColumn n k S).product (activeColumn n k S) ↔
      i ∈ activeColumn n k S ∧ j ∈ activeColumn n k S := List.mem_product
  simp only [hProd,mem_activeColumn n k S (hkj.trans_le hji) hi,mem_activeColumn n k S hkj (hji.trans_lt hi)]
  by_cases heI : lookup S i k = zeroRect <;> by_cases heJ : lookup S j k = zeroRect <;> simp [heI,heJ]

private theorem exact_zero_of_rectContains_zeroRect {z : ℂ} (h : RectContains zeroRect z) : z = 0 := by
  simp only [RectContains,zeroRect,DyadicComplexRect.ofInts,DyadicInterval.ofInt,zero_mul,
    Contains,endpoint,Int.cast_zero,zero_div] at h
  exact Complex.ext (le_antisymm h.1.2 h.1.1) (le_antisymm h.2.2 h.2.1)

theorem encloses_step208 {n k : ℕ} {A : ℕ → ℕ → ℂ} {S : LowerTriangle}
    (hA : Encloses208 n k S A) (hDiag : ∀ i, k ≤ i → i < n → (A i i).im = 0)
    (hk : k < n) (hs : 0 < (lookup S k k).re.lo ∨ (lookup S k k).re.hi < 0) :
    Encloses208 n (k+1) (step208 n k S) (exactStep A k) := by
  intro i j hkj hji hi
  have hkj' : k < j := by omega
  have hki : k ≤ i := hkj'.le.trans hji
  have hj := hji.trans_lt hi
  have hRect : RectContains (schurUpdate (lookup S i j) (lookup S i k) (lookup S j k) (lookup S k k).re)
      (exactStep A k i j) :=
    rectContains_schurUpdate (hA i j hkj'.le hji hi) (hA i k le_rfl hki hi)
      (hA j k le_rfl hkj'.le hj) (hA k k le_rfl le_rfl hk).1 hs
  rw [lookup_step208 n k S hkj' hji hi]
  by_cases hz : lookup S i k = zeroRect ∨ lookup S j k = zeroRect
  · rw [ite_eq_left hz]
    have he : exactStep A k i j = A i j := by
      rcases hz with h | h
      · have hi0 := hA i k le_rfl hki hi
        rw [h] at hi0
        simp [exactStep,exact_zero_of_rectContains_zeroRect hi0]
      · have hj0 := hA j k le_rfl hkj'.le hj
        rw [h] at hj0
        simp [exactStep,exact_zero_of_rectContains_zeroRect hj0]
    rw [he]
    exact hA i j hkj'.le hji hi
  rw [ite_eq_right hz,correctedEntry]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact rectContains_realDiagonal hRect ((exactStep_diagonal_im A k i).trans (hDiag i hki hi))
  · rw [ite_eq_right hij]
    exact hRect

def replayFrom208 (n k : ℕ) : ℕ → LowerTriangle → Except ℕ (List DyadicInterval)
  | 0, _ => .ok []
  | fuel+1, S =>
    let p := (lookup S k k).re
    if 0 < p.lo ∨ p.hi < 0 then
      (replayFrom208 n (k+1) fuel (step208 n k S)).map (p :: ·)
    else .error k

def replay208 (n : ℕ) (S : LowerTriangle) : Except ℕ (List DyadicInterval) := replayFrom208 n 0 n S

def separatedAt72 (p : DyadicInterval) : Prop := 0 < (coarsen p).lo ∨ (coarsen p).hi < 0

instance (p : DyadicInterval) : Decidable (separatedAt72 p) := by
  unfold separatedAt72
  infer_instance

theorem replayFrom208_sound {n k fuel : ℕ} {A : ℕ → ℕ → ℂ} {S : LowerTriangle} {pivots : List DyadicInterval}
    (hlen : k+fuel = n) (hA : Encloses208 n k S A)
    (hDiag : ∀ i, k ≤ i → i < n → (A i i).im = 0)
    (hr : replayFrom208 n k fuel S = .ok pivots) (hP : ∀ p ∈ pivots, separatedAt72 p) :
    ExactReplay n k A (pivots.map coarsen) := by
  induction fuel generalizing k S A pivots with
  | zero =>
    have hp : pivots = [] := by simpa [replayFrom208] using hr.symm
    subst pivots
    exact .done (by omega)
  | succ fuel ih =>
    have hk : k < n := by omega
    let p := (lookup S k k).re
    by_cases hs : 0 < p.lo ∨ p.hi < 0
    · have hEncl := encloses_step208 hA hDiag hk hs
      have hd (i : ℕ) (hi : k+1 ≤ i) (hin : i < n) : (exactStep A k i i).im = 0 :=
        (exactStep_diagonal_im A k i).trans (hDiag i (by omega) hin)
      change (if 0 < p.lo ∨ p.hi < 0 then
        (replayFrom208 n (k+1) fuel (step208 n k S)).map (p :: ·) else .error k) = _ at hr
      rw [ite_eq_left hs] at hr
      cases hTail : replayFrom208 n (k+1) fuel (step208 n k S) with
      | error a => simp [Except.map,hTail] at hr
      | ok tail =>
        have hList : p :: tail = pivots := by simpa [Except.map,hTail] using hr
        subst pivots
        refine .next hk (coarsen_contains (hA k k le_rfl le_rfl hk).1) (hP p (by simp)) ?_
        exact ih (by omega) hEncl hd hTail (fun q hq => hP q (List.mem_cons_of_mem _ hq))
    · simp [replayFrom208,show ¬ (0 < (lookup S k k).re.lo ∨ (lookup S k k).re.hi < 0) from hs] at hr

/-! The 72-bit coarsening is used only for the exact pivot theorem. The
initialization, Schur updates and sign decisions above use 208-bit ticks. -/
theorem replay208_inertia_of_finEntries {n : ℕ} {S : LowerTriangle} {A : ℕ → ℕ → ℂ}
    {pivots : List DyadicInterval} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hEntry : ∀ i j : Fin n, A i.val j.val = M i j) (hEnclose : Encloses208 n 0 S A)
    (hReplay : replay208 n S = .ok pivots) (hP : ∀ p ∈ pivots, separatedAt72 p) :
    {i | hM.eigenvalues i < 0}.ncard = negativeCount (pivots.map coarsen) ∧
      ∀ i, hM.eigenvalues i ≠ 0 := by
  have hDiag (i : ℕ) (hi : i < n) : (A i i).im = 0 := by
    let j : Fin n := ⟨i,hi⟩
    have h := congrArg Complex.im (hM.apply j j)
    change (starRingEnd ℂ (M j j)).im = (M j j).im at h
    rw [Complex.conj_im] at h
    rw [hEntry j j]
    linarith
  exact (replayFrom208_sound (zero_add n) hEnclose (fun i _ => hDiag i) hReplay hP).inertia_fin hM hEntry

end PeriodicAcoustic.Class63.Dyadic208
