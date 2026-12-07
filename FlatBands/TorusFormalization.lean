import FlatBands.CompactRellich
import FlatBands.RellichFinite

open Filter Set TopologicalSpace
open scoped Topology

namespace FlatBands.TorusFibre
open FourierTorus

variable {n : ℕ}

/-- The weak energy set equals the singular set of the bounded resolvent
transform of the shifted fibre. -/
theorem mem_weakEnergies_iff_resolvent_not_isUnit (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n)
    {s E : ℝ} (hs : s ∈ admissible D j) :
    E ∈ weakEnergies D k j s ↔
      ¬ IsUnit (1 - (((E + commonMassShift D : ℝ) : ℂ) •
        fibreResolvent D k j (commonMassShift D) (s : ℂ))) := by
  let R := fibreResolvent D k j (commonMassShift D) (s : ℂ)
  let K := (((E + commonMassShift D : ℝ) : ℂ) • R)
  have hR : IsCompactOperator R := isCompactOperator_fibreResolvent D k j (commonMassShift D) (s : ℂ)
  have hK : IsCompactOperator K := hR.smul (((E + commonMassShift D : ℝ) : ℂ))
  rw [mem_weakEnergies_iff_resolvent D k j s E hs]
  change (∃ v : L2T n, v ≠ 0 ∧ K v = v) ↔ ¬ IsUnit (1 - K)
  have hspectrum : (1 : ℂ) ∈ spectrum ℂ K ↔ ¬ IsUnit (1 - K) := by simp [spectrum.mem_iff]
  rw [← hspectrum, ← hK.hasEigenvalue_iff_mem_spectrum one_ne_zero]
  constructor
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using he), hv⟩
  · intro h
    obtain ⟨v, hv, hne⟩ := h.exists_hasEigenvector
    exact ⟨v, hne, by simpa using Module.End.mem_eigenspace_iff.mp hv⟩

/-- The local analytic eigenpair condition for the physical one-entry pencil. -/
theorem hasAnalyticWeakClusters (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) :
    HasAnalyticWeakClusters D k j := by
  let _ := separableSpace_L2T n
  apply hasAnalyticWeakClusters_of_resolventClusters
  apply hasLocalResolventClusters_of_finiteRellich
    (fun H _ _ _ _ A a hA hS => finiteDimensional_rellichGerm hA hS) (admissible_isOpen D j)
  · intro s hs
    obtain ⟨a, ha, hc⟩ := exists_coercive_commonMassShift D k j hs
    have hol := analyticAt_fibreResolvent D k j (commonMassShift D) s a ha hc
    exact hol.restrictScalars.comp (Complex.ofRealCLM.analyticAt s)
  · exact fun s _ => isCompactOperator_fibreResolvent D k j (commonMassShift D) (s : ℂ)
  · intro s hs
    obtain ⟨a, ha, hc⟩ := exists_coercive_commonMassShift D k j hs
    exact isSelfAdjoint_fibreResolvent D k j (commonMassShift D) s a ha hc

/-- The comparison and flat-pair conclusions of Theorem 1 for one changed
diagonal entry of a bounded measurable periodic tensor. -/
theorem oneEntry_theorem (D : Coefficients n) (j : Fin n) :
    (∀ p : ℝ × ℝ, p.1 ∈ admissible D j → ∃ U ∈ 𝓝 p,
      (axialComparison D j ∩ U).Finite ∧ (axialFlatPairs D j ∩ U).Finite) ∧
    (∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ admissible D j → BddBelow W → BddAbove W →
      (axialComparison D j ∩ (J ×ˢ W)).Finite ∧ (axialFlatPairs D j ∩ (J ×ˢ W)).Finite) ∧
    (Prod.fst '' axialComparison D j).Countable ∧ (Prod.fst '' axialFlatPairs D j).Countable := by
  obtain ⟨hloc, hfin, hc, hsub, hf⟩ := oneEntry_conclusion_of_analyticWeakClusters D j
    (hasAnalyticWeakClusters D 0 j) (hasAnalyticWeakClusters D (axialPhase j) j)
  refine ⟨?_, ?_, hc, hf⟩
  · intro p hp
    obtain ⟨U, hU, hUF⟩ := hloc p hp
    exact ⟨U, hU, hUF, hUF.subset (inter_subset_inter_left _ hsub)⟩
  · intro J W hJ hJI hWl hWu
    have hF := hfin hJ hJI hWl hWu
    exact ⟨hF, hF.subset (inter_subset_inter_left _ hsub)⟩

end FlatBands.TorusFibre
