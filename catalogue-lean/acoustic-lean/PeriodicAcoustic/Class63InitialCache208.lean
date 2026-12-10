import PeriodicAcoustic.Class63KernelReplayChunks208
import PeriodicAcoustic.Class63LiteralReplay208

/-! Verify a literal sparse initialization separately from elimination.
Every listed value is checked and every omitted key is proved irrelevant. -/

namespace PeriodicAcoustic.Class63

open Class52 Class52.IntervalReplay Dyadic208

def checkInitial208SparseSupport (columns : ℕ → List ℕ) (R : Cached208Entries) : Bool :=
  R.all fun v => decide (v.1.2 ∈ columns v.1.1)

def checkInitial208Row (columns : ℕ → List ℕ) (entry : ℕ → ℕ → DyadicComplexRect)
    (R : Cached208Entries) (a : ℕ) : Bool :=
  let S := restore208 R
  (columns a).all fun b => decide (lookup S a b = entry a b)

theorem lookup_restore208_eq_zero_of_checkSupport {columns : ℕ → List ℕ} {R : Cached208Entries}
    {a b : ℕ} (hSupport : checkInitial208SparseSupport columns R = true) (hb : b ∉ columns a) :
    lookup (restore208 R) a b = zeroRect := by
  unfold checkInitial208SparseSupport at hSupport
  have hKey : (R.map Prod.fst).contains (a,b) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨⟨⟨a',b'⟩,z⟩,hz,hEq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    cases hEq
    exact hb (of_decide_eq_true (List.all_eq_true.mp hSupport ((a,b),z) hz))
  unfold lookup restore208
  exact Std.HashMap.getD_ofList_of_contains_eq_false hKey

theorem replay208_eq_of_checkInitialCache {n : ℕ} {columns : ℕ → List ℕ}
    {entry : ℕ → ℕ → DyadicComplexRect} {R : Cached208Entries}
    (hSupport : checkInitial208SparseSupport columns R = true)
    (hRows : ∀ a < n, checkInitial208Row columns entry R a = true) :
    replay208 n (restore208 R) = replay208 n (initializeLowerCandidates n columns entry) := by
  apply replay208_eq_of_initialLookups
  intro a b hba ha
  rw [lookup_initializeLowerCandidates _ _ _ hba ha]
  by_cases hb : b ∈ columns a
  · rw [ite_eq_left hb]
    exact of_decide_eq_true (List.all_eq_true.mp (hRows a ha) b hb)
  · rw [ite_eq_right hb]
    exact lookup_restore208_eq_zero_of_checkSupport hSupport hb

theorem literalReplay208_eq_of_checkInitialCache (i : Fin 7) (upper : Bool)
    (R : Cached208Entries)
    (hSupport : checkInitial208SparseSupport (sparseLiftColumns i) R = true)
    (hRows : ∀ a < (windowRow i).liftSize,
      checkInitial208Row (sparseLiftColumns i) (literalRoundedEntry208 i upper) R a = true) :
    replay208 (windowRow i).liftSize (restore208 R) = literalReplay208 i upper :=
  replay208_eq_of_checkInitialCache hSupport hRows

end PeriodicAcoustic.Class63
