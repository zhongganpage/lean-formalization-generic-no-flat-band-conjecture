import PeriodicAcoustic.Class62CombinedLaurentBound

/-! The two orientations of each removed exterior edge give the exact
real contribution before the Gaussian coefficients are grouped. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class59 Class65

theorem reverseOrientedSharpenedTerms_pairing_eq_conj (f : CellL2)
    (i j : DetuningRow) (x : GaussianRat) :
    ((orientedSharpenedTerms j i (-star x)).map (horizontalLaurentPairing f)).sum =
      conj ((orientedSharpenedTerms i j x).map (horizontalLaurentPairing f)).sum := by
  rw [orientedSharpenedTerms_pairing_eq, orientedSharpenedTerms_pairing_eq]
  simp only [map_neg, GaussianRat.toComplex_star, inner_smul_right, map_sub, map_mul,
    inner_conj_symm]
  ring

def sharpenedHighEdgeTerms (n r : ℤ) : List HorizontalLaurentTerm :=
  let i : DetuningRow := (n,r)
  let j : DetuningRow := (n-2,r-1)
  let x := sharpenedCrossingEntry n r
  orientedSharpenedTerms i j x ++ orientedSharpenedTerms j i (-star x)

theorem sharpenedHighEdgeTerms_pairing_re {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (n r : ℤ) (hn : -1 ≤ n ∧ n ≤ 2) :
    let f := formGraphValue 0 u
    (((sharpenedHighEdgeTerms n r).map (horizontalLaurentPairing f)).sum).re =
        -2 * (horizontalSecondCenterPairing f n r).re := by
  unfold sharpenedHighEdgeTerms
  simp only [List.map_append, List.sum_append, Complex.add_re,
    reverseOrientedSharpenedTerms_pairing_eq_conj, Complex.conj_re,
    sharpenedOrientedPairing_eq_neg_secondCenter_re u hu n r hn]
  ring

theorem sharpenedHighEdgeTerms_flatMap_pairing_re {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (E : List DetuningRow) (hE : ∀ p ∈ E, -1 ≤ p.1 ∧ p.1 ≤ 2) :
    let f := formGraphValue 0 u
    (((E.flatMap (fun p => sharpenedHighEdgeTerms p.1 p.2)).map
        (horizontalLaurentPairing f)).sum).re =
      -2 * (E.map (fun p => (horizontalSecondCenterPairing f p.1 p.2).re)).sum := by
  induction E with
  | nil => simp
  | cons p E ih =>
      have hp := hE p (by simp)
      have htail : ∀ q ∈ E, -1 ≤ q.1 ∧ q.1 ≤ 2 := fun q hq => hE q (by simp [hq])
      simp only [List.flatMap_cons, List.map_append, List.sum_append, Complex.add_re,
        List.map_cons, List.sum_cons, sharpenedHighEdgeTerms_pairing_re u hu p.1 p.2 hp, ih htail]
      ring

/-- All overlapping terms in an arbitrary finite collection of exterior
links combine before the modulus, as required in the sharpened test. -/
theorem abs_sharpenedHighEdgeSum_le_rounded {e β : ℝ}
    (u : formGraph 0) (hu : normalizedPencil e (zeroVerticalPhase β) u = 0)
    (E : List DetuningRow) (hE : ∀ p ∈ E, -1 ≤ p.1 ∧ p.1 ≤ 2) :
    let f := formGraphValue 0 u
    let L := E.flatMap (fun p => sharpenedHighEdgeTerms p.1 p.2)
    let K := (L.map horizontalLaurentKey).toFinset
    |-2 * (E.map (fun p => (horizontalSecondCenterPairing f p.1 p.2).re)).sum| ≤
      ∑ k ∈ K, ((sharpenedRoundedModulus (combinedLaurentCoefficient L k) : ℝ) / 100000000) *
        ‖horizontalRowAt f k.1‖ * ‖horizontalRowAt f k.2.1‖ := by
  dsimp only
  rw [← sharpenedHighEdgeTerms_flatMap_pairing_re u hu E hE]
  apply abs_horizontalLaurentPairing_sum_re_le_rounded
  intro t ht
  exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)

end PeriodicAcoustic.Class62

