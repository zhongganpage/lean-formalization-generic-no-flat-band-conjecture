import PeriodicAcoustic.Class65RoundedLowMatrix
import PeriodicAcoustic.Class65GlobalHighPairing

/-! The full low crossing sum is bounded by the exact symmetric rounded
low-strip matrix, with no loss of either of its orientations. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class62

private theorem listSum_flatMap_map {α β : Type*} (L : List α) (F : α → List β) (g : β → ℝ) :
    ((L.flatMap F).map g).sum = (L.map (fun a => ((F a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

private theorem listSum_toList {α : Type*} (S : Finset α) (f : α → ℝ) :
    (S.toList.map f).sum = ∑ a ∈ S, f a := by
  classical
  rw [← List.sum_toFinset _ S.nodup_toList, Finset.toList_toFinset]

theorem baseLowPlacements_weighted_eq (p : DetuningRegime) (z : DetuningRow → ℝ) :
    (p.baseLowPlacements.map (fun t => t.2*z t.1.1*z t.1.2)).sum =
      ∑ i ∈ p.lowEdges, ∑ a : ForceOffset, ∑ b : ForceOffset,
        let j := (i.1-2,i.2-1)
        ((p.lowPlacement i.2 (p.forceInputGrid j b) (p.forceInputGrid i a) : ℝ)/100000000)*
          z (forceInput j b)*z (forceInput i a) := by
  unfold baseLowPlacements
  simp_rw [listSum_flatMap_map]
  simp only [List.map_map, Function.comp_def]
  simp_rw [listSum_toList]
  rfl

private theorem tsum_horizontalLowOppositePairing_eq_sum (p : DetuningRegime) (f : CellL2) (n : ℤ) :
    (∑' r : ℤ, p.horizontalLowOppositePairing f n r) =
      ∑ r ∈ p.lowVerticalLayers, p.horizontalOppositePairing f n r := by
  rw [tsum_eq_sum (s := p.lowVerticalLayers)]
  · apply Finset.sum_congr rfl
    intro r hr
    simp [horizontalLowOppositePairing, (p.mem_lowVerticalLayers r).mp hr]
  · intro r hr
    have h : ¬ (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip) :=
      fun h => hr ((p.mem_lowVerticalLayers r).mpr h)
    simp [horizontalLowOppositePairing, h]

/-- Bound the complete actual low strip pairing by the full two-sided
placement sum of the nonnegative low matrix. -/
theorem neg_lowCrossingSum_le_roundedLowWeight (p : DetuningRegime) {e β : ℝ}
    (hβ : HorizontalSquaresAvoid e p.lowerOffset p.upperMargin β)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u;
    -2*(∑ n : Fin 2, ∑' r : ℤ, p.horizontalLowOppositePairing f (n.val : ℤ) r).re ≤
      ∑' k : DetuningRow × DetuningRow, p.roundedLowWeight k.1 k.2*
        horizontalRowNorm f k.1*horizontalRowNorm f k.2 := by
  dsimp only
  let f := formGraphValue 0 u
  rw [p.lowWeight_pairing_eq_placements (horizontalRowNorm f), p.baseLowPlacements_weighted_eq]
  simp_rw [p.tsum_horizontalLowOppositePairing_eq_sum]
  have hFin (M : ℤ → ℂ) :
      (∑ n : Fin 2, M (n.val : ℤ)) = ∑ n ∈ ({0,1} : Finset ℤ), M n := by
    simp [Fin.sum_univ_two]
  have hiFin := hFin (fun n => ∑ r ∈ p.lowVerticalLayers, p.horizontalOppositePairing f n r)
  rw [show (∑ n : Fin 2, ∑ r ∈ p.lowVerticalLayers, p.horizontalOppositePairing
      ((formGraphValue 0) u) (n.val : ℤ) r) =
    ∑ n ∈ ({0,1} : Finset ℤ), ∑ r ∈ p.lowVerticalLayers, p.horizontalOppositePairing f n r from hiFin]
  have hEdge : (∑ n ∈ ({0,1} : Finset ℤ), ∑ r ∈ p.lowVerticalLayers,
      p.horizontalOppositePairing f n r) =
        ∑ i ∈ p.lowEdges, p.horizontalOppositePairing f i.1 i.2 :=
    (Finset.sum_product _ _ (fun i => p.horizontalOppositePairing f i.1 i.2)).symm
  rw [hEdge, Complex.re_sum, show (-2 : ℝ) = 2*(-1) by norm_num, mul_assoc, neg_one_mul,
    ← Finset.sum_neg_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hn,hr⟩ := Finset.mem_product.mp hi
  have hn' : i.1 = 0 ∨ i.1 = 1 := by simpa using hn
  have hr' := (p.mem_lowVerticalLayers i.2).mp hr
  exact (neg_le_abs _).trans (p.abs_horizontalOpposite_le_lowRounded hβ u hu
    i.1 i.2 hn' hr'.1 hr'.2)

end PeriodicAcoustic.Class65.DetuningRegime
