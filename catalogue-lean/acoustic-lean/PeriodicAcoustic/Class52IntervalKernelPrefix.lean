import PeriodicAcoustic.Class52IntervalKernelInitialCache
import PeriodicAcoustic.Class52IntervalKernelPanels

/-! The first pivots of source-order interval elimination depend only on
the leading principal block. -/

namespace PeriodicAcoustic.Class52.IntervalReplay.Kernel

/-- Agreement on the part of the lower triangle that can contribute to
the remaining pivots of the leading block. -/
def AgreesOnLeading (m k : ℕ) (S T : Triangle) : Prop :=
  ∀ i j, k ≤ j → j ≤ i → i < m → lookup S i j = lookup T i j

private theorem agreesOnLeading_step {m n k : ℕ} {S T : Triangle}
    (hmn : m ≤ n) (h : AgreesOnLeading m k S T) :
    AgreesOnLeading m (k+1) (step n k S) (step m k T) := by
  intro i j hkj hji hi
  rw [lookup_step n k S (by omega) hji (hi.trans_le hmn),
    lookup_step m k T (by omega) hji hi,
    h i j (by omega) hji hi, h i k le_rfl (by omega) hi,
    h j k le_rfl (by omega) (by omega), h k k le_rfl le_rfl (by omega)]

/-- A replay of the leading block computes exactly the same pivots as
the same prefix of the larger source-order replay. -/
theorem replayFrom_eq_of_agreesOnLeading {m n k fuel : ℕ} {S T : Triangle}
    (hmn : m ≤ n) (hlen : k+fuel ≤ m) (h : AgreesOnLeading m k S T) :
    replayFrom n k fuel S = replayFrom m k fuel T := by
  induction fuel generalizing k S T with
  | zero => rfl
  | succ fuel ih =>
      have hk : k < m := by omega
      simp only [replayFrom, h k k le_rfl le_rfl hk,
        ih (by omega) (agreesOnLeading_step hmn h)]

/-- Check only the rows visited before stopping. All entries through
each of those diagonals are checked against the actual panel. -/
theorem panelReplayPrefix_eq_of_cache {r : WindowRow} {wholeOnly : Bool}
    {R : CachedRows} {m : ℕ} (hm : m ≤ r.indices.card)
    (hCheck : ∀ i < m, checkPanelCacheRow r wholeOnly R i = true) :
    replayFrom r.indices.card 0 m (panelTriangle r wholeOnly) =
      replay m (restoreRows R) := by
  change _ = replayFrom m 0 m (restoreRows R)
  apply replayFrom_eq_of_agreesOnLeading hm (by simp)
  intro i j _ hji hi
  exact (lookup_panelTriangle r wholeOnly hji (hi.trans_le hm)).trans
    (lookup_of_checkPanelCacheRow hji (hCheck i hi)).symm

end PeriodicAcoustic.Class52.IntervalReplay.Kernel