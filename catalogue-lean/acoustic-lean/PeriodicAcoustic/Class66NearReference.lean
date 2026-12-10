import PeriodicAcoustic.Class66NeighborhoodCaps
import PeriodicAcoustic.Class66AllEnergy

/-! The all-energy criterion written as a neighborhood of a smooth
line-signed reference, with no input derivative caps on that neighborhood. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39 Class60

set_option maxHeartbeats 1000000 in
/-- A single coordinate derivative neighborhood and a single interval
of matching parameters preserve all-energy omission. -/
theorem exists_matchedField_noFlatOn_univ_of_near_line_reference
    (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hPos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ c c₀ δ : ℝ) (hθ₀ : 0 < θ₀) (hc : 0 < c) (hc₀ : 0 < c₀) (hδ : 0 < δ)
    (href : SmoothPeriodicScalar (fun x => (A.field x 0 0 : ℂ)))
    (hMat : ∀ x, c ≤ A.field x 0 0) (hFloor : ∀ n : ℤ, c₀ ≤ |axialMomentum a n|)
    (hEll : RealElliptic (matchedField (fun x => A.field x 0 0) C 0) c)
    (hNoFlat : NoFlatOn (matchedField (fun x => A.field x 0 0) C 0) univ)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ G u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (G : Finset Index) (u : Index → ℂ),
        δ*(∑ n ∈ G, ‖u n‖^2) ≤ stationarySignedFiniteForm A a θ₀ G u) :
    ∃ d₀ > 0, ∃ γ₀ > 0,
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        MatchedProfileCloseness d₀ (α-(fun x => A.field x 0 0)) →
        ∀ γ ∈ Icc 0 γ₀, NoFlatOn (matchedField α C γ) univ := by
  let r := fun x => A.field x 0 0
  obtain ⟨B,hB,hBounds⟩ := exists_matchedProfile_neighborhood_caps r href
  obtain ⟨B₀,hB₀,hRef⟩ := exists_matchedProfile_reference_bounds r href
  let J := ∑ ij : Fin 2 × Fin 2, |C ij.1 ij.2|
  have hJ : 0 ≤ J := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCsize (i j : Fin 2) : |C i j| ≤ B+J := by
    have h : |C i j| ≤ J := Finset.single_le_sum (fun ij _ => abs_nonneg (C ij.1 ij.2))
      (Finset.mem_univ (i,j))
    exact h.trans (le_add_of_nonneg_left (zero_le_one.trans hB))
  have hUpper (x : Cell) : r x ≤ B₀+1 := by
    have h : |r x| ≤ B₀ := by simpa only [Function.iterate_zero,id_eq] using hRef.1 0 (by decide) x
    exact ((le_abs_self _).trans h).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨d,hd,γ₀,hγ₀,hAll⟩ :=
    exists_matchedField_noFlatOn_univ_of_line_tests A C hC hPos a θ₀ c c₀ δ
      (B+J) B B (B₀+1) hθ₀ hc hc₀ hδ (by positivity) (zero_le_one.trans hB)
      (zero_le_one.trans hB) (by positivity) hCsize href hMat hUpper hFloor hEll hNoFlat hline hzero
  refine ⟨min d 1,lt_min hd zero_lt_one,γ₀,hγ₀,fun α hs hDiff γ hγ => ?_⟩
  obtain ⟨hSize,hDer⟩ := hBounds α hs (hDiff.mono (min_le_right _ _))
  exact hAll α hs γ hγ (fun x => (hSize x).trans (le_add_of_nonneg_right hJ))
    hDer.2.1 hDer.2.2 hDer.1 (hDiff.mono (min_le_left _ _)).1

end PeriodicAcoustic.Class66
