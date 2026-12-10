import PeriodicAcoustic.Class62SharpenedPhysicalLaurent

/-! Combine equal output, input, and horizontal-frequency entries before
taking a modulus. Repeated coefficient contributions remain in the sum. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class65 Class49.AnalyticStrip

abbrev HorizontalLaurentKey := DetuningRow × DetuningRow × ℤ

def horizontalLaurentKey (t : HorizontalLaurentTerm) : HorizontalLaurentKey :=
  (t.1,t.2.1,t.2.2.1)

def combinedLaurentCoefficient (L : List HorizontalLaurentTerm) (k : HorizontalLaurentKey) : GaussianRat :=
  (L.map (fun t => if horizontalLaurentKey t = k then t.2.2.2 else 0)).sum

def horizontalLaurentUnitPairing (f : CellL2) (k : HorizontalLaurentKey) : ℂ :=
  inner ℂ (horizontalRowAt f k.1) (horizontalShift k.2.2 (horizontalRowAt f k.2.1))

theorem horizontalLaurentPairing_eq_coefficient_mul (f : CellL2) (t : HorizontalLaurentTerm) :
    horizontalLaurentPairing f t =
      GaussianRat.toComplex t.2.2.2 * horizontalLaurentUnitPairing f (horizontalLaurentKey t) := by
  exact inner_smul_right _ _ _

theorem horizontalLaurentPairing_sum_eq_combined (f : CellL2) (L : List HorizontalLaurentTerm)
    (K : Finset HorizontalLaurentKey) (hK : ∀ t ∈ L, horizontalLaurentKey t ∈ K) :
    (L.map (horizontalLaurentPairing f)).sum =
      ∑ k ∈ K, GaussianRat.toComplex (combinedLaurentCoefficient L k) * horizontalLaurentUnitPairing f k := by
  induction L with
  | nil => simp [combinedLaurentCoefficient]
  | cons t L ih =>
      have ht := hK t (by simp)
      have hL (a : HorizontalLaurentTerm) (ha : a ∈ L) : horizontalLaurentKey a ∈ K :=
        hK a (List.mem_cons_of_mem t ha)
      rw [List.map_cons, List.sum_cons, ih hL, horizontalLaurentPairing_eq_coefficient_mul]
      simp only [combinedLaurentCoefficient, List.map_cons, List.sum_cons, map_add, add_mul,
        Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.sum_eq_single_of_mem (horizontalLaurentKey t) ht]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]

theorem norm_horizontalLaurentUnitPairing_le (f : CellL2) (k : HorizontalLaurentKey) :
    ‖horizontalLaurentUnitPairing f k‖ ≤ ‖horizontalRowAt f k.1‖ * ‖horizontalRowAt f k.2.1‖ := by
  unfold horizontalLaurentUnitPairing
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [horizontalShift_norm]

/-- This bound rounds each *combined* Laurent coefficient once at its
horizontal shift, exactly as the sharpened high matrix does. -/
theorem abs_horizontalLaurentPairing_sum_re_le_rounded (f : CellL2) (L : List HorizontalLaurentTerm)
    (K : Finset HorizontalLaurentKey) (hK : ∀ t ∈ L, horizontalLaurentKey t ∈ K) :
    |((L.map (horizontalLaurentPairing f)).sum).re| ≤
      ∑ k ∈ K, ((sharpenedRoundedModulus (combinedLaurentCoefficient L k) : ℝ) / 100000000) *
        ‖horizontalRowAt f k.1‖ * ‖horizontalRowAt f k.2.1‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [horizontalLaurentPairing_sum_eq_combined f L K hK]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (sharpenedRoundedModulus_dominates _) (norm_horizontalLaurentUnitPairing_le f k)
    (norm_nonneg _) (by positivity)

/-- Finite high-edge placements with both orientations and precisely the
principal row filter used by the original numerical replay. -/
def sharpenedPhysicalHighTerms (g : DetuningGrid) : List HorizontalLaurentTerm :=
  let L := (List.range 4).flatMap fun (n0 : ℕ) =>
    (List.range (g.width+1)).flatMap fun (r0 : ℕ) =>
      let n := (n0 : ℤ)-1
      let r := (r0 : ℤ)-(g.radius : ℤ)
      if r.natAbs ≤ g.strip ∧ (r-1).natAbs ≤ g.strip then []
      else
        let x := sharpenedCrossingEntry n r
        orientedSharpenedTerms (n,r) (n-2,r-1) x ++
          orientedSharpenedTerms (n-2,r-1) (n,r) (-star x)
  L.filter fun t => g.contains t.1 && g.contains t.2.1

end PeriodicAcoustic.Class62

