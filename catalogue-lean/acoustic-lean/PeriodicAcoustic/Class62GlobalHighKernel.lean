import PeriodicAcoustic.Class62GlobalPhysicalLaurent
import PeriodicAcoustic.Class62HorizontalSecondCenterSum

/-! The infinite high Laurent symbol is exactly the exterior portion of
the physical removed crossing sum on a kernel. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65

private theorem sharpenedAxialHops_nodup' : sharpenedAxialHops.Nodup := by decide +kernel

private theorem sharpenedAxialHops_toFinset' : sharpenedAxialHops.toFinset = Finset.univ := by
  decide +kernel

private theorem highSlotPairing_eq_term (strip : ℕ) (f : CellL2) (slot : HighLaurentSlot) (r : ℤ) :
    highSlotPairing strip f slot r =
      horizontalLaurentPairing f ((highSlotKey slot r).1,(highSlotKey slot r).2.1,
        (highSlotKey slot r).2.2,highSlotCoefficient strip slot r) := by
  rw [horizontalLaurentPairing_eq_coefficient_mul]
  rfl

private theorem highSlotPairing_oriented_sum (strip : ℕ) (f : CellL2)
    (n : Fin 4) (r : ℤ) (d : Bool)
    (h : ¬ (r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip)) :
    let n' := highLaurentTop n
    let i : DetuningRow := if d then (n'-2,r-1) else (n',r)
    let j : DetuningRow := if d then (n',r) else (n'-2,r-1)
    let x := if d then -star (sharpenedCrossingEntry n' r) else sharpenedCrossingEntry n' r
    (∑ b : Bool, ∑ a : AxialHop, highSlotPairing strip f (n,d,b,a) r) =
      ((orientedSharpenedTerms i j x).map (horizontalLaurentPairing f)).sum := by
  dsimp only
  rw [Fintype.sum_bool, add_comm]
  unfold orientedSharpenedTerms sharpenedAxialRow
  simp only [List.map_append, List.sum_append, List.map_map]
  simp only [← List.sum_toFinset _ sharpenedAxialHops_nodup', sharpenedAxialHops_toFinset']
  congr 1
  all_goals
    apply Finset.sum_congr rfl
    intro a _
    cases d <;> simp only [highSlotPairing_eq_term, highSlotCoefficient, highSlotKey,
      highSlotEndpoints, highSlotHopInput, sharpenedAxialHopGaussian, detunedSecondCenterGaussian,
      h, Bool.false_eq_true, ite_true, ite_false, Function.comp_apply]

theorem highSlotPairing_sum_eq_highEdge (strip : ℕ) (f : CellL2) (n : Fin 4) (r : ℤ) :
    (∑ d : Bool, ∑ b : Bool, ∑ a : AxialHop, highSlotPairing strip f (n,d,b,a) r) =
      if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
        ((sharpenedHighEdgeTerms (highLaurentTop n) r).map (horizontalLaurentPairing f)).sum := by
  by_cases h : r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip
  · simp [highSlotPairing, highSlotCoefficient, highSlotEndpoints, detunedSecondCenterGaussian, h]
  · rw [ite_eq_right h, Fintype.sum_bool, highSlotPairing_oriented_sum strip f n r false h,
      highSlotPairing_oriented_sum strip f n r true h]
    simp only [Bool.false_eq_true, ite_true, ite_false, sharpenedHighEdgeTerms,
      List.map_append, List.sum_append]
    exact add_comm _ _

set_option maxHeartbeats 1000000 in
/-- The actual kernel exterior error equals the grouped full-lattice
Laurent commutator. Each local shift was combined before taking a modulus. -/
theorem fullHighLaurentPairing_re_eq_exterior {e β : ℝ}
    (strip : ℕ) (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0) :
    let f := formGraphValue 0 u
    (∑' k, GaussianRat.toComplex (fullHighCoefficient strip k)*horizontalLaurentUnitPairing f k).re =
      ∑' r : ℤ, if r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip then 0 else
        -2 * ∑ n : Fin 4, (horizontalSecondCenterPairing f (highLaurentTop n) r).re := by
  dsimp only
  let f := formGraphValue 0 u
  rw [tsum_highSlotPairing_eq_combined strip f]
  let T : ℤ × HighLaurentSlot → ℂ := fun a => highSlotPairing strip f a.2 a.1
  have hT' := (Equiv.prodComm ℤ HighLaurentSlot).summable_iff.mpr
    (summable_highSlotPairings strip f)
  have hT : Summable T := hT'
  have hFlip := (Equiv.prodComm ℤ HighLaurentSlot).tsum_eq
    (fun a : HighLaurentSlot × ℤ => highSlotPairing strip f a.1 a.2)
  change (∑' a, T a) = _ at hFlip
  rw [← hFlip]
  have hOuter := hT.hasSum.prod_fiberwise (fun r =>
    (summable_of_hasFiniteSupport (Set.toFinite (Function.support (fun a : HighLaurentSlot => T (r,a))))).hasSum)
  have hRe := (Complex.reCLM.hasSum hOuter).tsum_eq
  change (∑' r, (∑' a : HighLaurentSlot, T (r,a)).re) = (∑' a, T a).re at hRe
  rw [← hRe]
  apply tsum_congr
  intro r
  rw [tsum_fintype]
  have hSum : (∑ slot : HighLaurentSlot, T (r,slot)) =
      ∑ n : Fin 4, ∑ d : Bool, ∑ b : Bool, ∑ a : AxialHop, highSlotPairing strip f (n,d,b,a) r := by
    simp only [Fintype.sum_prod_type, T]
  rw [hSum]
  simp_rw [highSlotPairing_sum_eq_highEdge]
  by_cases h : r.natAbs ≤ strip ∧ (r-1).natAbs ≤ strip
  · simp [h]
  · simp only [ite_eq_right h, Complex.re_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ =>
      sharpenedHighEdgeTerms_pairing_re u hu (highLaurentTop n) r (highLaurentTop_mem n))

end PeriodicAcoustic.Class62

