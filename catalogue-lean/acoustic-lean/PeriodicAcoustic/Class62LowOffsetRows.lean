import PeriodicAcoustic.Class62FullLowMatrix
import PeriodicAcoustic.Class62SharpenedSupport

/-! Replace the stored nonzero force rows by the exact finite offset set
when both crossing heights are inside the low strip. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class62

private theorem listSum_filterMap_low {I A M : Type*} [AddMonoid M] (L : List I)
    (F : I → Option A) (P : A → M) :
    ((L.filterMap F).map P).sum = (L.map (fun i => ((F i).map P).getD 0)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => cases h : F i <;> simp [h,ih]

theorem listSum_finRange_low {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ a : Fin n, f a := by
  classical
  rw [← List.sum_toFinset _ (List.nodup_finRange _)]
  congr 1
  ext a
  simp

theorem localForceData_sum_eq {M : Type*} [AddCommMonoid M] (g : DetuningGrid) (p : DetuningRow)
    (P : DetuningRow × ℕ → M) (hContains : ∀ k : ForceOffset, g.contains (forceInput p k) = true)
    (hZero : ∀ q : DetuningRow, P (q,0) = 0) :
    ((localForceData g p).map P).sum = ∑ k : ForceOffset, P (forceInput p k,forceInputGrid p k) := by
  unfold localForceData
  rw [listSum_flatMap_low,listSum_finRange_low,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [listSum_filterMap_low,listSum_finRange_low]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hv : forceInputGrid p (a,b) = 0
  · simp [hv,hZero]
  · simp [hv,hContains]

theorem sharpened_low_forceInput_contains (n r : ℤ) (hn : -3 ≤ n ∧ n ≤ 2)
    (hr : r.natAbs ≤ sharpenedGrid.strip) (k : ForceOffset) :
    sharpenedGrid.contains (forceInput (n,r) k) = true := by
  have ha := forceInput_axial_mem_core (n,r) k hn
  have hv := forceInput_inside_widened_strip (n,r) k sharpenedGrid.strip hr
  exact (sharpenedGrid.contains_eq_true_iff _).mpr ⟨ha.1,ha.2,hv.trans (by decide)⟩

theorem lowStripPlacement_swap (g : DetuningGrid) (n r : ℤ) (a b : ℕ) :
    lowStripPlacement g n r a b = lowStripPlacement g n r b a := by
  unfold lowStripPlacement
  rw [mul_right_comm (centerCrossingMilli n) a b]

theorem lowStripPlacement_left_zero (g : DetuningGrid) (n r : ℤ) (b : ℕ) :
    lowStripPlacement g n r 0 b = 0 := by simp [lowStripPlacement,roundUpQuotient]

theorem lowStripPlacement_right_zero (g : DetuningGrid) (n r : ℤ) (a : ℕ) :
    lowStripPlacement g n r a 0 = 0 := by simp [lowStripPlacement,roundUpQuotient]

end PeriodicAcoustic.Class62

