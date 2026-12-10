import PeriodicAcoustic.Class62HorizontalEdgeCosts

/-! Match every physical low or exterior edge with the separately rounded
placements of the preliminary error matrix. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class59 Class65

abbrev ForceOffset := Fin 5 × Fin 3

def forceInput (p : DetuningRow) (k : ForceOffset) : DetuningRow :=
  (p.1-((k.1.val : ℤ)-2), p.2-((k.2.val : ℤ)-1))

def forceInputGrid (p : DetuningRow) (k : ForceOffset) : ℕ :=
  forceEntryMillion p.1 (forceInput p k).1 ((k.2.val : ℤ)-1)

def horizontalRowNorm (f : CellL2) (p : DetuningRow) : ℝ :=
  ‖horizontalFourierRow f p.1 p.2‖

theorem horizontalRowNorm_nonneg (f : CellL2) (p : DetuningRow) :
    0 ≤ horizontalRowNorm f p := norm_nonneg _

theorem forceInput_axial_mem_core (p : DetuningRow) (k : ForceOffset)
    (hp : -3 ≤ p.1 ∧ p.1 ≤ 2) : -5 ≤ (forceInput p k).1 ∧ (forceInput p k).1 ≤ 4 := by
  dsimp only [forceInput]
  have h := k.1.isLt
  omega

theorem horizontalForceBound_eq_forceInput_sum (f : CellL2) (p : DetuningRow) :
    horizontalForceBound f p.1 p.2 =
      ∑ k : ForceOffset, (forceInputGrid p k : ℝ) / 1000000 * horizontalRowNorm f (forceInput p k) := by
  rw [Fintype.sum_prod_type]
  rfl

theorem detuningGrid_gap_pos (g : DetuningGrid) (r : ℤ)
    (h : g.strip^2 < g.lowerMargin) (hr : r.natAbs ≤ g.strip) : 0 < g.gap r := by
  unfold DetuningGrid.gap
  exact lt_min (by omega) (Nat.sub_pos_of_lt ((Nat.pow_le_pow_left hr 2).trans_lt h))

theorem detuningGrid_gap_cast (g : DetuningGrid) (r : ℤ)
    (h : g.strip^2 < g.lowerMargin) (hr : r.natAbs ≤ g.strip) :
    (g.gap r : ℝ) = min (12+(r : ℝ)^2) ((g.lowerMargin : ℝ)-(r : ℝ)^2) := by
  have hR := (Nat.pow_le_pow_left hr 2).trans h.le
  unfold DetuningGrid.gap
  rw [Nat.cast_min, Nat.cast_add, Nat.cast_sub hR, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  norm_num

theorem abs_secondCenterLow_le_rounded_placements {e β : ℝ}
    (g : DetuningGrid) (hGrid : g.strip^2 < g.lowerMargin)
    (hβ : HorizontalSquaresAvoid e g.lowerMargin 12 β)
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) (hr : r.natAbs ≤ g.strip) (hj : (r-1).natAbs ≤ g.strip) :
    let f := formGraphValue 0 u
    let p := (n,r)
    let q := (n-2,r-1)
    |(horizontalSecondCenterPairing f n r).re| ≤
      ∑ a : ForceOffset, ∑ b : ForceOffset,
        ((lowStripPlacement g n r (forceInputGrid q b) (forceInputGrid p a) : ℝ) / 100000000) *
          horizontalRowNorm f (forceInput q b) * horizontalRowNorm f (forceInput p a) := by
  dsimp only
  let f := formGraphValue 0 u
  let p := (n,r)
  let q := (n-2,r-1)
  let X (b : ForceOffset) := (forceInputGrid q b : ℝ) / 1000000 * horizontalRowNorm f (forceInput q b)
  let Y (a : ForceOffset) := (forceInputGrid p a : ℝ) / 1000000 * horizontalRowNorm f (forceInput p a)
  have hpr := detuningGrid_gap_pos g r hGrid hr
  have hpj := detuningGrid_gap_pos g (r-1) hGrid hj
  have hp : 0 < (g.gap r : ℝ) := by exact_mod_cast hpr
  have hq : 0 < (g.gap (r-1) : ℝ) := by exact_mod_cast hpj
  have he := abs_horizontalSecondCenterPairing_le_low hβ u hu n r
    ((detuningGrid_gap_cast g r hGrid hr) ▸ hp) ((detuningGrid_gap_cast g (r-1) hGrid hj) ▸ hq)
  rw [norm_secondCenterShiftCoefficient_eq_grid n hn, ← detuningGrid_gap_cast g r hGrid hr,
    ← detuningGrid_gap_cast g (r-1) hGrid hj] at he
  change _ ≤ ((centerCrossingMilli n : ℝ) / 1000) *
    (horizontalForceBound f q.1 q.2 / (g.gap (r-1) : ℝ)) *
    (horizontalForceBound f p.1 p.2 / (g.gap r : ℝ)) at he
  rw [horizontalForceBound_eq_forceInput_sum f q, horizontalForceBound_eq_forceInput_sum f p] at he
  apply he.trans
  change ((centerCrossingMilli n : ℝ) / 1000) * ((∑ b, X b) / (g.gap (r-1) : ℝ)) *
    ((∑ a, Y a) / (g.gap r : ℝ)) ≤ _
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  calc
    _ = (((centerCrossingMilli n : ℝ) / 1000) * ((forceInputGrid q b : ℝ) / 1000000) *
        ((forceInputGrid p a : ℝ) / 1000000) /
        ((g.gap r : ℝ) * (g.gap (r-1) : ℝ))) *
        horizontalRowNorm f (forceInput q b) * horizontalRowNorm f (forceInput p a) := by
      dsimp only [X, Y]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lowStripPlacement_dominates g n r (forceInputGrid q b) (forceInputGrid p a) hpr hpj)
      (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)

theorem abs_secondCenterExterior_le_rounded_placements {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    let f := formGraphValue 0 u
    let p := (n,r)
    let q := (n-2,r-1)
    |(horizontalSecondCenterPairing f n r).re| ≤
      (∑ b : ForceOffset, ((exteriorPlacement n r (forceInputGrid q b) : ℝ) / 100000000) *
        horizontalRowNorm f (forceInput q b) * horizontalRowNorm f p) +
      (∑ a : ForceOffset, ((exteriorPlacement n r (forceInputGrid p a) : ℝ) / 100000000) *
        horizontalRowNorm f q * horizontalRowNorm f (forceInput p a)) := by
  dsimp only
  let f := formGraphValue 0 u
  let p := (n,r)
  let q := (n-2,r-1)
  have he := abs_horizontalSecondCenterPairing_le_exterior u hu n r
  rw [norm_secondCenterShiftCoefficient_eq_grid n hn] at he
  change _ ≤ ((centerCrossingMilli n : ℝ) / 1000 / |2*(r : ℝ)-1|) *
    (horizontalForceBound f q.1 q.2 * horizontalRowNorm f p +
      horizontalRowNorm f q * horizontalForceBound f p.1 p.2) at he
  rw [horizontalForceBound_eq_forceInput_sum f q, horizontalForceBound_eq_forceInput_sum f p] at he
  refine he.trans ?_
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul]
  have hd : (r : ℝ)^2-((r : ℝ)-1)^2 = 2*(r : ℝ)-1 := by ring
  apply add_le_add
  · apply Finset.sum_le_sum
    intro b _
    have h := exteriorPlacement_dominates n r (forceInputGrid q b)
    rw [hd] at h
    calc
      _ = (((centerCrossingMilli n : ℝ) / 1000) * ((forceInputGrid q b : ℝ) / 1000000) /
          |2*(r : ℝ)-1|) * horizontalRowNorm f (forceInput q b) * horizontalRowNorm f p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)
  · apply Finset.sum_le_sum
    intro a _
    have h := exteriorPlacement_dominates n r (forceInputGrid p a)
    rw [hd] at h
    calc
      _ = (((centerCrossingMilli n : ℝ) / 1000) * ((forceInputGrid p a : ℝ) / 1000000) /
          |2*(r : ℝ)-1|) * horizontalRowNorm f q * horizontalRowNorm f (forceInput p a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
        (horizontalRowNorm_nonneg _ _)) (horizontalRowNorm_nonneg _ _)

end PeriodicAcoustic.Class62

