import PeriodicAcoustic.Class62SharpenedHashSemantics
import PeriodicAcoustic.Class62DetuningGridIndex

/-! Decode the original sparse calculator's coefficients into the
physical horizontal Laurent entries and the resulting quadratic bound. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

theorem sharpenedPhysicalHighTerms_contains (g : DetuningGrid) (t : HorizontalLaurentTerm)
    (ht : t ∈ sharpenedPhysicalHighTerms g) :
    g.contains t.1 = true ∧ g.contains t.2.1 = true := by
  unfold sharpenedPhysicalHighTerms at ht
  simpa only [Bool.and_eq_true] using (List.mem_filter.mp ht).2

theorem combinedEncodedCoefficient_eq_combinedLaurent (g : DetuningGrid)
    (p q : DetuningRow) (h : ℤ) (hp : g.contains p = true) (hq : g.contains q = true) :
    combinedEncodedCoefficient g (sharpenedPhysicalHighTerms g) (g.index p,g.index q,h) =
      combinedLaurentCoefficient (sharpenedPhysicalHighTerms g) (p,q,h) := by
  unfold combinedEncodedCoefficient combinedLaurentCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hContains := sharpenedPhysicalHighTerms_contains g t ht
  have he : encodedLaurentKey g t = (g.index p,g.index q,h) ↔ horizontalLaurentKey t = (p,q,h) := by
    simp only [encodedLaurentKey, horizontalLaurentKey, Prod.mk.injEq,
      g.index_inj_of_contains hContains.1 hp, g.index_inj_of_contains hContains.2 hq]
  simp only [he]

/-- Reading the original integer-keyed calculator at a physical output,
input, and horizontal frequency returns the actual combined coefficient. -/
theorem sharpenedCommutatorCoefficients_getD_eq_physical (g : DetuningGrid)
    (p q : DetuningRow) (h : ℤ) (hp : g.contains p = true) (hq : g.contains q = true) :
    (sharpenedCommutatorCoefficients g).getD (g.index p,g.index q,h) 0 =
      combinedLaurentCoefficient (sharpenedPhysicalHighTerms g) (p,q,h) := by
  rw [sharpenedCommutatorCoefficients_getD_eq_combinedPhysical,
    combinedEncodedCoefficient_eq_combinedLaurent g p q h hp hq]

/-- The exact physical principal block of the high commutator is controlled
by the entries actually stored by the numerical coefficient generator. -/
theorem abs_sharpenedPrincipalHighPairing_le_literal_coefficients
    (g : DetuningGrid) (f : CellL2) :
    let L := sharpenedPhysicalHighTerms g
    let K := (L.map horizontalLaurentKey).toFinset
    |((L.map (horizontalLaurentPairing f)).sum).re| ≤
      ∑ k ∈ K, ((sharpenedRoundedModulus ((sharpenedCommutatorCoefficients g).getD
        (g.index k.1,g.index k.2.1,k.2.2) 0) : ℝ) / 100000000) *
        ‖horizontalRowAt f k.1‖ * ‖horizontalRowAt f k.2.1‖ := by
  dsimp only
  let L := sharpenedPhysicalHighTerms g
  let K := (L.map horizontalLaurentKey).toFinset
  have hK (t : HorizontalLaurentTerm) (ht : t ∈ L) : horizontalLaurentKey t ∈ K :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  refine (abs_horizontalLaurentPairing_sum_re_le_rounded f L K hK).trans_eq ?_
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  have h := sharpenedPhysicalHighTerms_contains g t ht
  have he := sharpenedCommutatorCoefficients_getD_eq_physical g t.1 t.2.1 t.2.2.1 h.1 h.2
  change (sharpenedCommutatorCoefficients g).getD
    (g.index (horizontalLaurentKey t).1,g.index (horizontalLaurentKey t).2.1,(horizontalLaurentKey t).2.2) 0 =
      combinedLaurentCoefficient L (horizontalLaurentKey t) at he
  rw [he]

end PeriodicAcoustic.Class62

