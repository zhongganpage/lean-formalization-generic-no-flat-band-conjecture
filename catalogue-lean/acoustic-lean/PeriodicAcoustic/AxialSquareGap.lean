import PeriodicAcoustic.AxialSlopeSign

/-! A uniform gap between the distinct periodic and antiperiodic axial
squared-momentum sets. -/

namespace PeriodicAcoustic

/-- A squared even and a squared odd multiple of π differ by at least π². -/
theorem axialSquareValues_distance {x y : ℝ} (hx : x ∈ axialSquareValues 0)
    (hy : y ∈ axialSquareValues Real.pi) : Real.pi ^ 2 ≤ |x-y| := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  let k : ℤ := (2*m)^2 - (2*n+1)^2
  have hk : k ≠ 0 := by
    intro hz
    have he : (2*m)^2 = (2*n+1)^2 := sub_eq_zero.mp hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h <;> omega
  have hK : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hp : 0 < |k| := abs_pos.mpr hk
    have h : (1 : ℤ) ≤ |k| := by omega
    exact_mod_cast h
  have he : (2 * Real.pi * (m : ℝ) + 0)^2 - (2 * Real.pi * (n : ℝ) + Real.pi)^2 =
      Real.pi ^ 2 * (k : ℝ) := by
    dsimp [k]
    push_cast
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
  exact (le_mul_of_one_le_right (sq_nonneg Real.pi) hK)

/-- At every real level one of the two axial spectra has a gap of π²/2.
The constant holds on the entire energy axis. -/
theorem one_axialSquareValues_uniform_gap (E : ℝ) :
    (∀ x ∈ axialSquareValues 0, Real.pi ^ 2 / 2 ≤ |x-E|) ∨
      (∀ x ∈ axialSquareValues Real.pi, Real.pi ^ 2 / 2 ≤ |x-E|) := by
  by_contra! h
  obtain ⟨⟨x, hx, hxE⟩, ⟨y, hy, hyE⟩⟩ := h
  have hd := axialSquareValues_distance hx hy
  have ht := abs_sub_le x E y
  rw [abs_sub_comm E y] at ht
  linarith only [hd, ht, hxE, hyE]

/-- The midpoint of 0 and π² shows that the common uniform gap is sharp. -/
theorem one_axialSquareValues_uniform_gap_optimal {b : ℝ}
    (h : ∀ E : ℝ, (∀ x ∈ axialSquareValues 0, b ≤ |x-E|) ∨
      (∀ x ∈ axialSquareValues Real.pi, b ≤ |x-E|)) : b ≤ Real.pi ^ 2 / 2 := by
  have hz : (0 : ℝ) ∈ axialSquareValues 0 := ⟨0, by simp⟩
  have hp : Real.pi ^ 2 ∈ axialSquareValues Real.pi := ⟨0, by simp⟩
  rcases h (Real.pi ^ 2 / 2) with h₀ | h₁
  · simpa only [zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ Real.pi^2/2 by positivity)] using h₀ 0 hz
  · have he : Real.pi ^ 2 - Real.pi ^ 2 / 2 = Real.pi ^ 2 / 2 := by ring
    simpa only [he, abs_of_nonneg (show 0 ≤ Real.pi^2/2 by positivity)] using h₁ _ hp

end PeriodicAcoustic
