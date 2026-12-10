import PeriodicAcoustic.Class52IntervalKernelPrefix
import PeriodicAcoustic.Class52Row3Geometry

/-! Three actual upper-comparison pivots of the 258-mode source panel,
including the mixed Schur update from its first off-diagonal entry. -/

namespace PeriodicAcoustic.Class52

open IntervalReplay

private def upperLeadingCache : Kernel.CachedRows :=
  [(0,[(0,encloseGaussian (17637,0))]),
   (1,[(1,encloseGaussian (17637,0))]),
   (2,[(0,encloseGaussian (-630,0)),(2,encloseGaussian (13347,0))])]

private theorem panelEntry_eq_scaledGaussian (r : WindowRow) (b : Bool) (i j : ℕ) :
    panelEntry r b i j = scaledGaussianMatrixEntry r.gamma1 r.gamma2
      (if b then r.upper else r.lower) r.indices b (panelLabel r i) (panelLabel r j) := by
  let a := panelLabel r i
  let d := panelLabel r j
  let e := if b then r.upper else r.lower
  change (if a = d ∨ d - a ∈ class52StencilDifferences then
    scaledGaussianMatrixEntry r.gamma1 r.gamma2 e r.indices b a d else (0,0)) =
      scaledGaussianMatrixEntry r.gamma1 r.gamma2 e r.indices b a d
  split
  · rfl
  · rename_i h
    exact (scaledGaussianMatrixEntry_eq_zero_of_not_difference _ _ _ _ _ _ _
      (fun he => h (Or.inl he)) (fun hd => h (Or.inr hd))).symm

private theorem upperLeadingCache_entry (i j : Fin 3) (hj : j ≤ i) :
    Kernel.lookup (Kernel.restoreRows upperLeadingCache) i.val j.val =
      encloseGaussian (panelEntry (windowRow 2) false i.val j.val) := by
  rw [panelEntry_eq_scaledGaussian,row3PanelLabel_eq_leading,row3PanelLabel_eq_leading]
  have hjNatural : j.val ≤ i.val := hj
  fin_cases i <;> fin_cases j <;> norm_num at hjNatural
  all_goals decide +kernel

private theorem upperLeadingCache_checks (i : ℕ) (hi : i < 3) :
    Kernel.checkPanelCacheRow (windowRow 2) false upperLeadingCache i = true := by
  unfold Kernel.checkPanelCacheRow
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  have hj3 : j < 3 := by omega
  have hji : j ≤ i := by omega
  exact decide_eq_true (upperLeadingCache_entry ⟨i,hi⟩ ⟨j,hj3⟩ hji)

/-- The first three pivots of the actual upper comparison. The last
interval records the outward rounding of the first Schur correction. -/
def row3UpperLeadingPivots : List DyadicInterval :=
  [DyadicInterval.ofInt 17637, DyadicInterval.ofInt 17637, ⟨62923154127642979116393312,62923154127642979116790212⟩]

theorem row3UpperReplayThree :
    Kernel.replayFrom (windowRow 2).indices.card 0 3
      (Kernel.panelTriangle (windowRow 2) false) = .ok row3UpperLeadingPivots := by
  rw [Kernel.panelReplayPrefix_eq_of_cache row3Leading_size upperLeadingCache_checks]
  decide +kernel

theorem row3UpperLeadingPivots_positive :
    ∀ p ∈ row3UpperLeadingPivots, 0 < p.lo := by
  intro p hp
  simp only [row3UpperLeadingPivots,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

end PeriodicAcoustic.Class52