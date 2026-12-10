import PeriodicAcoustic.Class65GlobalPhysicalLaurent

/-! The full signed high error, summed over both actual vertical crossing
chains, equals the combined Laurent pairing on the physical kernel. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class65.DetuningRegime

open Class59 Class62

private theorem sharpenedAxialHops_nodup : sharpenedAxialHops.Nodup := by decide +kernel
private theorem sharpenedAxialHops_toFinset : sharpenedAxialHops.toFinset = Finset.univ := by
  decide +kernel

private theorem orientedHighTerms_eq_hop_sum (p : DetuningRegime) (f : CellL2)
    (i j : DetuningRow) (x : GaussianRat) :
    ((p.orientedHighTerms i j x).map (horizontalLaurentPairing f)).sum =
      (∑ a : AxialHop,
        horizontalLaurentPairing f (i, (j.1-axialHopLabel a 0,j.2-axialHopLabel a 2),
          axialHopLabel a 1,-(x*p.axialHopGaussian j.1 a))) +
      (∑ a : AxialHop,
        horizontalLaurentPairing f ((i.1-axialHopLabel a 0,i.2-axialHopLabel a 2),j,
          -axialHopLabel a 1,star (p.axialHopGaussian i.1 a)*x)) := by
  unfold orientedHighTerms axialRow
  simp only [List.map_append, List.sum_append, List.map_map]
  rw [← List.sum_toFinset _ sharpenedAxialHops_nodup, ← List.sum_toFinset _ sharpenedAxialHops_nodup,
    sharpenedAxialHops_toFinset]
  simp only [axialHopGaussian, Function.comp_apply]
  abel

private theorem highLaurentSlotPairing_as_term (p : DetuningRegime) (f : CellL2)
    (slot : HighLaurentSlot) (r : ℤ) :
    let k := highLaurentSlotKey slot r
    p.highLaurentSlotPairing f slot r =
      horizontalLaurentPairing f (k.1,k.2.1,k.2.2,p.highLaurentSlotCoefficient slot r) := by
  dsimp only
  rw [horizontalLaurentPairing_eq_coefficient_mul]
  rfl

def horizontalHighOppositePairing (p : DetuningRegime) (f : CellL2) (n r : ℤ) : ℂ :=
  if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0 else p.horizontalOppositePairing f n r

def horizontalLowOppositePairing (p : DetuningRegime) (f : CellL2) (n r : ℤ) : ℂ :=
  if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then p.horizontalOppositePairing f n r else 0

private theorem horizontalShift_zero (U : Class49.AnalyticStrip.Horizontal) :
    horizontalShift 0 U = U := by
  apply lp.ext
  funext m
  simp

theorem summable_horizontalOppositePairing (p : DetuningRegime) (f : CellL2) (n : ℤ) :
    Summable (fun r => p.horizontalOppositePairing f n r) := by
  simpa only [horizontalShift_zero, horizontalOppositePairing] using
    summable_horizontalVerticalPairing f n (n-2) 0 1 (fun _ => p.oppositeShiftCoefficient n)
      (norm_nonneg _) (fun _ => le_rfl)

theorem summable_horizontalHighOppositePairing (p : DetuningRegime) (f : CellL2) (n : ℤ) :
    Summable (fun r => p.horizontalHighOppositePairing f n r) := by
  have h := (p.summable_horizontalOppositePairing f n).indicator
    {r : ℤ | ¬ (r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip)}
  refine h.congr ?_
  intro r
  by_cases hr : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip <;>
    simp [horizontalHighOppositePairing, Set.indicator, hr]

theorem summable_horizontalLowOppositePairing (p : DetuningRegime) (f : CellL2) (n : ℤ) :
    Summable (fun r => p.horizontalLowOppositePairing f n r) := by
  have h := (p.summable_horizontalOppositePairing f n).indicator
    {r : ℤ | r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip}
  refine h.congr ?_
  intro r
  by_cases hr : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip <;>
    simp [horizontalLowOppositePairing, Set.indicator, hr]

private theorem sum_highLaurentSlots_at_edge (p : DetuningRegime) (f : CellL2) (n : Fin 2) (r : ℤ) :
    (∑ i : Bool × Bool × AxialHop, p.highLaurentSlotPairing f (n,i) r) =
      if r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip then 0
      else ((p.highEdgeTerms n.val r).map (horizontalLaurentPairing f)).sum := by
  by_cases hr : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip
  · rw [ite_eq_left hr]
    apply Finset.sum_eq_zero
    rintro ⟨d,b,a⟩ _
    cases d <;> cases b <;>
      simp [highLaurentSlotPairing, highLaurentSlotCoefficient, detunedCrossingGaussian, hr]
  · rw [ite_eq_right hr]
    simp only [highEdgeTerms, List.map_append, List.sum_append, p.orientedHighTerms_eq_hop_sum,
      Fintype.sum_prod_type, Fintype.sum_bool, p.highLaurentSlotPairing_as_term,
      highLaurentSlotKey, highLaurentSlotCoefficient, slotEndpoints, Bool.false_eq_true, ite_false,
      ite_true, hopInputRow, detunedCrossingGaussian, hr]
    abel

/-- The exact combined Gaussian high coefficients give the negative
physical high-center contribution, now with all vertical layers present. -/
theorem fullHighLaurentPairing_re_eq_highCrossings (p : DetuningRegime) (β e : ℝ)
    (u : formGraph 0) (hu : p.normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u
    (∑' k, GaussianRat.toComplex (p.fullHighLaurentCoefficient k)*horizontalLaurentUnitPairing f k).re =
      -2*(∑ n : Fin 2, ∑' r : ℤ, p.horizontalHighOppositePairing f (n.val : ℤ) r).re := by
  dsimp only
  let f := formGraphValue 0 u
  rw [p.tsum_highLaurentSlotPairing_eq_combined]
  have hSum := p.summable_highLaurentSlotPairings f
  rw [hSum.tsum_prod, tsum_fintype, Fintype.sum_prod_type]
  have hSlots (n : Fin 2) :
      (∑ i : Bool × Bool × AxialHop, ∑' r : ℤ, p.highLaurentSlotPairing f (n,i) r) =
        ∑' r : ℤ, ∑ i : Bool × Bool × AxialHop, p.highLaurentSlotPairing f (n,i) r := by
    rw [← Summable.tsum_finsetSum (fun i (_ : i ∈ (Finset.univ : Finset (Bool × Bool × AxialHop))) =>
      (p.summable_norm_highLaurentSlotPairing f (n,i)).of_norm)]
  simp_rw [hSlots]
  simp only [Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hn : (n.val : ℤ) = 0 ∨ (n.val : ℤ) = 1 := by
    have h := n.isLt
    omega
  have hSums : Summable (fun r : ℤ => ∑ i : Bool × Bool × AxialHop,
      p.highLaurentSlotPairing f (n,i) r) := summable_sum (fun i _ =>
        (p.summable_norm_highLaurentSlotPairing f (n,i)).of_norm)
  rw [← (Complex.hasSum_re hSums.hasSum).tsum_eq,
    ← (Complex.hasSum_re (p.summable_horizontalHighOppositePairing f (n.val : ℤ)).hasSum).tsum_eq,
    ← tsum_mul_left]
  apply tsum_congr
  intro r
  rw [p.sum_highLaurentSlots_at_edge]
  by_cases hr : r.natAbs ≤ p.strip ∧ (r-1).natAbs ≤ p.strip
  · simp [horizontalHighOppositePairing, hr]
  · rw [ite_eq_right hr, horizontalHighOppositePairing, ite_eq_right hr]
    exact p.highEdgeTerms_pairing_re β e u hu (n.val : ℤ) r hn

end PeriodicAcoustic.Class65.DetuningRegime
