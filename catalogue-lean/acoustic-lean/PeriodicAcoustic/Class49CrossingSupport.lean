import PeriodicAcoustic.Class49DirectEdgeCommutator

/-! The physical Fourier support of the opposite-sign crossing. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class49

private theorem freq_axial (j : Fin 9) :
    0 ≤ freq j 0 ∧ (2 ≤ freq j 0 → freq j = g 2 0 1) := by
  have h : ∀ j : Fin 9, 0 ≤ freq j 0 ∧ (2 ≤ freq j 0 → freq j = g 2 0 1) := by
    decide +kernel
  exact h j

private theorem frequency_axial {q : Index} (hq : q ∈ tensor.frequencies) :
    0 ≤ q 0 ∧ (2 ≤ q 0 → q = g 2 0 1) := by
  change q ∈ frequencies at hq
  unfold frequencies at hq
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hq
  exact freq_axial j

/-- A nonzero direct positive-from-negative entry must cross from -1 to 1
with one vertical Fourier step and no shift of the first transverse label. -/
theorem realCrossing_support (k : Phase) {p q : Index} (hp : 0 < p 0) (hq : q 0 < 0)
    (hne : tensor.blochEntry k p q ≠ 0) :
    q 0 = -1 ∧ p = g 1 (q 1) (q 2+1) := by
  have hlag : 2 ≤ (p-q) 0 := by
    change 2 ≤ p 0-q 0
    omega
  have hzero : p-q ≠ 0 := by
    intro h
    rw [h] at hlag
    norm_num at hlag
  have hneg : -(p-q) ∉ tensor.frequencies := by
    intro h
    have hh := (frequency_axial h).1
    change 0 ≤ -((p-q) 0) at hh
    omega
  have hpos : p-q ∈ tensor.frequencies := by
    by_contra hp'
    apply hne
    simp [TrigTensor.blochEntry, tensor.coefficient_eq_zero_of_outside _ _ _ hzero hp' hneg]
  have hh := (frequency_axial hpos).2 hlag
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  change p 0-q 0 = 2 at h0
  change p 1-q 1 = 0 at h1
  change p 2-q 2 = 1 at h2
  refine ⟨by omega, ?_⟩
  funext i
  fin_cases i
  · change p 0 = 1
    omega
  · change p 1 = q 1
    omega
  · change p 2 = q 2+1
    omega

/-- Exact formula for every entry across the two signed axial subspaces. -/
theorem realCrossing_blochEntry_of_sign (k : Phase) (hk : k 0 = 0)
    {p q : Index} (hp : 0 < p 0) (hq : q 0 < 0) :
    tensor.blochEntry k p q =
      if q 0 = -1 ∧ p = g 1 (q 1) (q 2+1) then (directEdgeAmplitude : ℂ) else 0 := by
  split_ifs with h
  · have hq' : q = g (-1) (q 1) (q 2) := by
      funext i
      fin_cases i
      · exact h.1
      · rfl
      · rfl
    calc
      _ = tensor.blochEntry k (g 1 (q 1) (q 2+1)) (g (-1) (q 1) (q 2)) :=
        congrArg₂ (tensor.blochEntry k) h.2 hq'
      _ = _ := by rw [realCrossing_blochEntry k hk, directEdgeAmplitude]; push_cast; ring
  · by_contra hn
    exact h (realCrossing_support k hp hq hn)

/-- The reverse edge is the conjugate entry, with the same real amplitude. -/
theorem realCrossing_blochEntry_reverse_of_sign (k : Phase) (hk : k 0 = 0)
    {p q : Index} (hp : 0 < p 0) (hq : q 0 < 0) :
    tensor.blochEntry k q p =
      if q 0 = -1 ∧ p = g 1 (q 1) (q 2+1) then (directEdgeAmplitude : ℂ) else 0 := by
  rw [tensor.blochEntry_hermitian k q p, realCrossing_blochEntry_of_sign k hk hp hq]
  split_ifs <;> simp

/-- Either orientation of a first-harmonic hop changes the conserved
second-harmonic label by one in absolute value. -/
theorem firstHarmonicLabel_step (n : Index) (j : Fin 9) (hj : freq j 0 = 1) :
    Int.natAbs (secondHarmonicLabel (n+freq j)-secondHarmonicLabel n) = 1 ∧
    Int.natAbs (secondHarmonicLabel (n-freq j)-secondHarmonicLabel n) = 1 := by
  have h : ∀ i : Fin 9, freq i 0 = 1 → Int.natAbs (secondHarmonicLabel (freq i)) = 1 := by
    decide +kernel
  have hAdd : secondHarmonicLabel (n+freq j)-secondHarmonicLabel n =
      secondHarmonicLabel (freq j) := by
    simp only [secondHarmonicLabel, Pi.add_apply]
    ring
  have hSub : secondHarmonicLabel (n-freq j)-secondHarmonicLabel n =
      -secondHarmonicLabel (freq j) := by
    simp only [secondHarmonicLabel, Pi.sub_apply]
    ring
  rw [hAdd, hSub, Int.natAbs_neg]
  exact ⟨h j hj, h j hj⟩

end PeriodicAcoustic.Class49
