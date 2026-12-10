import PeriodicAcoustic.Class52IntervalPanels

/-! Reading the optimized source initializer returns exactly the
Gaussian enclosure, including when a zero entry has been omitted. -/

namespace PeriodicAcoustic.Class52.IntervalReplay

theorem panelInitialTriangle_lookup_eq_enclose (r : WindowRow) (wholeOnly : Bool)
    {i j : ℕ} (hji : j ≤ i) (hi : i < r.indices.card) :
    lookup (panelInitialTriangle r wholeOnly) i j = encloseGaussian (panelEntry r wholeOnly i j) := by
  have hlookup : lookup (panelInitialTriangle r wholeOnly) i j =
      if j ∈ panelCandidateColumns r i then encloseGaussian (panelEntry r wholeOnly i j)
      else zeroRect := by
    change lookup (initializeLowerCandidates r.indices.card (panelCandidateColumns r)
      (fun a b => encloseGaussian (panelEntry r wholeOnly a b))) i j = _
    exact lookup_initializeLowerCandidates _ _ _ hji hi
  rw [hlookup]
  by_cases hc : j ∈ panelCandidateColumns r i
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    have h := panelInitialTriangle_encloses r wholeOnly i j (Nat.zero_le j) hji hi
    rw [hlookup, ite_eq_right hc] at h
    let q := panelEntry r wholeOnly i j
    have hre : (DyadicInterval.ofInt 0).Contains (q.1 : ℝ) := h.1
    have him : (DyadicInterval.ofInt 0).Contains (q.2 : ℝ) := h.2
    have hre' : (q.1 : ℝ) = 0 := by
      simpa only [DyadicInterval.ofInt, zero_mul, DyadicInterval.endpoint, Int.cast_zero, zero_div]
        using le_antisymm hre.2 hre.1
    have him' : (q.2 : ℝ) = 0 := by
      simpa only [DyadicInterval.ofInt, zero_mul, DyadicInterval.endpoint, Int.cast_zero, zero_div]
        using le_antisymm him.2 him.1
    have hq : q = (0, 0) := Prod.ext (by exact_mod_cast hre') (by exact_mod_cast him')
    change _ = encloseGaussian q
    rw [hq]
    rfl

end PeriodicAcoustic.Class52.IntervalReplay
