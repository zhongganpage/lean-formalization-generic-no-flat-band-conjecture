import PeriodicAcoustic.Class62GlobalHighCoefficientTerms

/-! The literal full high Laurent coefficient matrix is Hermitian and
uses only the checked axial and vertical lattice bands. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class62

open Class59 Class65

def reverseHighKey (k : HorizontalLaurentKey) : HorizontalLaurentKey :=
  (k.2.1,k.1,-k.2.2)

private theorem reverseHighKey_involutive : Function.Involutive reverseHighKey := by
  rintro ⟨p,q,h⟩
  simp [reverseHighKey]

private def reverseHighSlot (s : HighLaurentSlot) : HighLaurentSlot :=
  (s.1,!s.2.1,!s.2.2.1,s.2.2.2)

private theorem reverseHighSlot_involutive : Function.Involutive reverseHighSlot := by
  rintro ⟨n,d,b,a⟩
  cases d <;> cases b <;> rfl

private def reverseHighSlotEquiv : HighLaurentSlot ≃ HighLaurentSlot :=
  ⟨reverseHighSlot,reverseHighSlot,reverseHighSlot_involutive,reverseHighSlot_involutive⟩

private theorem highSlotKey_reverse (s : HighLaurentSlot) (r : ℤ) :
    highSlotKey (reverseHighSlot s) r = reverseHighKey (highSlotKey s r) := by
  obtain ⟨n,d,b,a⟩ := s
  cases d <;> cases b <;> simp [reverseHighSlot, reverseHighKey, highSlotKey, highSlotEndpoints]

private theorem highSlotCoefficient_reverse (strip : ℕ) (s : HighLaurentSlot) (r : ℤ) :
    highSlotCoefficient strip (reverseHighSlot s) r = star (highSlotCoefficient strip s r) := by
  obtain ⟨n,d,b,a⟩ := s
  cases d <;> cases b <;>
    simp [reverseHighSlot, highSlotCoefficient, highSlotEndpoints, star_mul]

theorem fullHighCoefficient_reverse (strip : ℕ) (k : HorizontalLaurentKey) :
    fullHighCoefficient strip (reverseHighKey k) = star (fullHighCoefficient strip k) := by
  classical
  let T := highSlotContribution strip
  rw [fullHighCoefficient_eq_slot_sum, fullHighCoefficient_eq_slot_sum, star_sum]
  change (∑ s, T (reverseHighKey k) s) = ∑ s, star (T k s)
  calc
    _ = ∑ s, T (reverseHighKey k) (reverseHighSlot s) :=
      (reverseHighSlotEquiv.sum_comp (T (reverseHighKey k))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      let t := reverseHighSlot s
      let r := k.1.2-(highSlotKey s 0).1.2
      let r' := (reverseHighKey k).1.2-(highSlotKey t 0).1.2
      have hKey (a : ℤ) : highSlotKey t a = reverseHighKey (highSlotKey s a) :=
        highSlotKey_reverse s a
      by_cases h : highSlotKey s r = k
      · have hh : highSlotKey t r = reverseHighKey k := by rw [hKey,h]
        have he : r' = r := by
          have hv := highSlotKey_outputVert t r
          rw [hh] at hv
          dsimp only [r']
          omega
        change (@ite GaussianRat (highSlotKey t r' = reverseHighKey k) (Classical.propDecidable _)
          (highSlotCoefficient strip t r') 0) =
          star (@ite GaussianRat (highSlotKey s r = k) (Classical.propDecidable _)
            (highSlotCoefficient strip s r) 0)
        rw [he, ite_eq_left hh, ite_eq_left h, highSlotCoefficient_reverse]
      · have hh : highSlotKey t r' ≠ reverseHighKey k := by
          intro he
          rw [hKey] at he
          have he' := reverseHighKey_involutive.injective he
          have hv := highSlotKey_outputVert s r'
          rw [he'] at hv
          have heq : r' = r := by dsimp only [r]; omega
          exact h (heq ▸ he')
        change (@ite GaussianRat (highSlotKey t r' = reverseHighKey k) (Classical.propDecidable _)
          (highSlotCoefficient strip t r') 0) =
          star (@ite GaussianRat (highSlotKey s r = k) (Classical.propDecidable _)
            (highSlotCoefficient strip s r) 0)
        rw [ite_eq_right hh, ite_eq_right h, star_zero]

theorem axialHopLabel_horizontal_le (a : AxialHop) : (axialHopLabel a 1).natAbs ≤ 2 := by
  fin_cases a <;> decide +kernel

theorem highSlotKey_bounds (slot : HighLaurentSlot) (r : ℤ) :
    let k := highSlotKey slot r
    (-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧ (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
      (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2 := by
  obtain ⟨n,d,b,a⟩ := slot
  have hn := highLaurentTop_mem n
  have ha := axialHopLabel_axial_le a
  have hv := axialHopLabel_vertical_le a
  have hh := axialHopLabel_horizontal_le a
  cases d <;> cases b <;> simp only [highSlotKey, highSlotEndpoints, highSlotHopInput,
    Bool.false_eq_true, ite_false, ite_true, Int.natAbs_neg] <;> omega

theorem fullHighCoefficient_zero_of_off_band (strip : ℕ) (k : HorizontalLaurentKey)
    (h : ¬ ((-5 ≤ k.1.1 ∧ k.1.1 ≤ 4) ∧ (-5 ≤ k.2.1.1 ∧ k.2.1.1 ≤ 4) ∧
      (k.1.2-k.2.1.2).natAbs ≤ 2 ∧ k.2.2.natAbs ≤ 2)) :
    fullHighCoefficient strip k = 0 := by
  unfold fullHighCoefficient combinedVerticalCoefficient
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro he
  apply h
  have hs := highSlotKey_bounds s (k.1.2-(highSlotKey s 0).1.2)
  dsimp only at hs
  rwa [he] at hs

/-- Sum the exact unrounded magnitudes over the horizontal shifts for one
ordered pair of physical rows. -/
def fullHighEntry (strip : ℕ) (p q : DetuningRow) : ℝ :=
  ∑' h : ℤ, ‖GaussianRat.toComplex (fullHighCoefficient strip (p,q,h))‖

theorem fullHighEntry_nonneg (strip : ℕ) (p q : DetuningRow) : 0 ≤ fullHighEntry strip p q :=
  tsum_nonneg (fun _ => norm_nonneg _)

theorem fullHighEntry_symm (strip : ℕ) (p q : DetuningRow) :
    fullHighEntry strip p q = fullHighEntry strip q p := by
  unfold fullHighEntry
  have he := (Equiv.neg ℤ).tsum_eq (fun h : ℤ =>
    ‖GaussianRat.toComplex (fullHighCoefficient strip (q,p,h))‖)
  change (∑' h, ‖GaussianRat.toComplex (fullHighCoefficient strip (q,p,-h))‖) = _ at he
  rw [← he]
  apply tsum_congr
  intro h
  have hs := fullHighCoefficient_reverse strip (p,q,h)
  change fullHighCoefficient strip (q,p,-h) = _ at hs
  rw [hs, GaussianRat.toComplex_star, Complex.norm_conj]

end PeriodicAcoustic.Class62

