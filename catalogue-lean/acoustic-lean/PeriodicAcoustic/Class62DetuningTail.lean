import PeriodicAcoustic.Class62SharpenedRounding

/-! Outward comparison for the cancellation-free exterior placements of
the Class 62 detuning matrix. -/

namespace PeriodicAcoustic.Class62

theorem roundUpQuotient_antitone_denominator (p : ℕ) {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    roundUpQuotient p q₂ ≤ roundUpQuotient p q₁ := by
  have hq₂ : 0 < q₂ := hq₁.trans_le hq
  have hq₁' : 0 < (q₁ : ℝ) := by exact_mod_cast hq₁
  have hq' : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast hq
  have h : (roundUpQuotient p q₂ : ℤ) ≤ roundUpQuotient p q₁ := by
    rw [roundUpQuotient_eq_intCeil _ _ hq₂, roundUpQuotient_eq_intCeil _ _ hq₁]
    exact Int.ceil_mono (div_le_div_of_nonneg_left (by positivity) hq₁' hq')
  exact_mod_cast h

theorem exteriorPlacement_le_of_gap_le (n r s : ℤ) (b : ℕ)
    (h : (2*r-1).natAbs ≤ (2*s-1).natAbs) :
    exteriorPlacement n s b ≤ exteriorPlacement n r b := by
  unfold exteriorPlacement
  exact roundUpQuotient_antitone_denominator _ (by
    have hp : 0 < (2*r-1).natAbs := Int.natAbs_pos.mpr (by omega)
    positivity) (by omega)

theorem exteriorPlacement_outward_nonneg (n t r s : ℤ) (b : ℕ)
    (ht : -2 ≤ t) (hr : 3 ≤ r) (hrs : r ≤ s) :
    exteriorPlacement n (s+t) b ≤ exteriorPlacement n (r+t) b := by
  apply exteriorPlacement_le_of_gap_le
  omega

theorem exteriorPlacement_outward_neg (n t r s : ℤ) (b : ℕ)
    (ht : t ≤ 2) (hr : r ≤ -3) (hrs : s ≤ r) :
    exteriorPlacement n (s+t) b ≤ exteriorPlacement n (r+t) b := by
  apply exteriorPlacement_le_of_gap_le
  omega

/-- An oriented exterior placement, where the edge top lies within two
vertical steps of the output and the input weight uses its axial label. -/
structure ExteriorTailPlacement where
  crossing : ℤ
  offset : ℤ
  inputAxial : ℤ
  force : ℕ
  deriving DecidableEq

def ExteriorTailPlacement.response (p : ExteriorTailPlacement) (r : ℤ) : ℕ :=
  exteriorPlacement p.crossing (r+p.offset) p.force * (100000*iterationSeedMilli p.inputAxial)

def fixedExteriorResponse (P : List ExteriorTailPlacement) (r : ℤ) : ℕ :=
  (P.map (fun p => p.response r)).sum

theorem fixedExteriorResponse_outward_nonneg (P : List ExteriorTailPlacement) {r s : ℤ}
    (hP : ∀ p ∈ P, -2 ≤ p.offset) (hr : 3 ≤ r) (hrs : r ≤ s) :
    fixedExteriorResponse P s ≤ fixedExteriorResponse P r := by
  induction P with
  | nil => simp [fixedExteriorResponse]
  | cons p P ih =>
    simp only [fixedExteriorResponse, List.map_cons, List.sum_cons]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (exteriorPlacement_outward_nonneg _ _ _ _ _
        (hP p (by simp)) hr hrs)
    · exact ih (fun q hq => hP q (by simp [hq]))

theorem fixedExteriorResponse_outward_neg (P : List ExteriorTailPlacement) {r s : ℤ}
    (hP : ∀ p ∈ P, p.offset ≤ 2) (hr : r ≤ -3) (hrs : s ≤ r) :
    fixedExteriorResponse P s ≤ fixedExteriorResponse P r := by
  induction P with
  | nil => simp [fixedExteriorResponse]
  | cons p P ih =>
    simp only [fixedExteriorResponse, List.map_cons, List.sum_cons]
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_right _ (exteriorPlacement_outward_neg _ _ _ _ _
        (hP p (by simp)) hr hrs)
    · exact ih (fun q hq => hP q (by simp [hq]))

private def tailCrossings : List ℤ := [-1,0,1,2]
private def tailForceAxials : List ℤ := [-5,-4,-3,-2,-1,0,1,2,3,4]
private def tailShifts : List ℤ := [-1,0,1]

/-- All stationary exterior placements incident to an output axial label.
The first two lists place a force row at the output coordinate. The last
two place its paired crossing endpoint at the output coordinate. -/
def fixedExteriorPlacements (n : ℤ) : List ExteriorTailPlacement :=
  let ofForce : List ExteriorTailPlacement := do
    let t ← tailCrossings
    let q ← tailShifts
    [⟨t,q,t-2,forceEntryMillion t n q⟩,
      ⟨t,q+1,t,forceEntryMillion (t-2) n q⟩]
  let ofEndpoint : List ExteriorTailPlacement := do
    let t ← tailCrossings
    let m ← tailForceAxials
    let q ← tailShifts
    (if n = t-2 then [⟨t,1,m,forceEntryMillion t m q⟩] else []) ++
      (if n = t then [⟨t,0,m,forceEntryMillion (t-2) m q⟩] else [])
  ofForce ++ ofEndpoint

theorem fixedExteriorPlacements_offset (n : ℤ) (p : ExteriorTailPlacement)
    (hp : p ∈ fixedExteriorPlacements n) : -2 ≤ p.offset ∧ p.offset ≤ 2 := by
  simp only [fixedExteriorPlacements, List.mem_append, List.bind_eq_flatMap,
    List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with ⟨t,_,q,hq,h⟩ | ⟨t,_,m,_,q,_,h⟩
  · simp only [tailShifts, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases h with rfl | rfl <;> simp only <;> omega
  · rcases h with h | h
    · split at h <;> simp_all
    · split at h <;> simp_all

/-- At a fixed axial label, the bounds at two outer layers extend along
the two half-lines with the same diagonal weight and the same frozen seed. -/
theorem fixedExteriorResponse_le_of_boundary (n : ℤ) {a b r : ℤ} {C : ℕ}
    (ha : 3 ≤ a) (hb : b ≤ -3)
    (hPos : 10*fixedExteriorResponse (fixedExteriorPlacements n) a ≤ C)
    (hNeg : 10*fixedExteriorResponse (fixedExteriorPlacements n) b ≤ C)
    (hr : a ≤ r ∨ r ≤ b) :
    10*fixedExteriorResponse (fixedExteriorPlacements n) r ≤ C := by
  rcases hr with hr | hr
  · exact (Nat.mul_le_mul_left 10 (fixedExteriorResponse_outward_nonneg _ (fun p hp =>
      (fixedExteriorPlacements_offset n p hp).1) ha hr)).trans hPos
  · exact (Nat.mul_le_mul_left 10 (fixedExteriorResponse_outward_neg _ (fun p hp =>
      (fixedExteriorPlacements_offset n p hp).2) hb hr)).trans hNeg

set_option maxHeartbeats 0 in
private theorem fixedExteriorResponse_literal_boundary (i : Fin 10) :
    let n := (i.val : ℤ)-5
    let C := 754953*signedWeightMilli n*(100000*iterationSeedMilli n)
    10*fixedExteriorResponse (fixedExteriorPlacements n) 29 ≤ C ∧
      10*fixedExteriorResponse (fixedExteriorPlacements n) (-29) ≤ C := by
  fin_cases i <;> decide +kernel

/-- The exact 0.754953 exterior ratio on the entire two-sided lattice. -/
theorem fixedExteriorResponse_sharpened_tail (n r : ℤ) (hnLower : -5 ≤ n) (hnUpper : n ≤ 4)
    (hr : 29 ≤ r.natAbs) :
    10*fixedExteriorResponse (fixedExteriorPlacements n) r ≤
      754953*signedWeightMilli n*(100000*iterationSeedMilli n) := by
  let i : Fin 10 := ⟨(n+5).toNat, by omega⟩
  have hi : (i.val : ℤ)-5 = n := by dsimp [i]; omega
  have h := fixedExteriorResponse_literal_boundary i
  dsimp only at h
  rw [hi] at h
  exact fixedExteriorResponse_le_of_boundary n (by decide) (by decide) h.1 h.2 (by omega)

end PeriodicAcoustic.Class62
