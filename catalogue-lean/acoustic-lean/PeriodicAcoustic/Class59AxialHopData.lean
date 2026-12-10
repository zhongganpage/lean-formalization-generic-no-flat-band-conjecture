import PeriodicAcoustic.Class59NormalizedRows
import PeriodicAcoustic.Class59Arithmetic
import Mathlib.Tactic.NormNum.RealSqrt

/-! The exact signed outgoing displacement table of the normalized axial
rows and its axial-grouped absolute Fourier sums. -/

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

open Class49

noncomputable section

abbrev AxialHop := Option (Fin 9 × Bool)

/-- Each stored frequency occurs with its conjugate frequency, besides
the constant background. -/
def axialHopLabel : AxialHop → Index
  | none => 0
  | some (j,s) => if s then -Class49.freq j else Class49.freq j

def axialHopWeightQ : AxialHop → ℚ
  | none => 33/20
  | some (j,_) => (![60,5,30,15,15,20,10,10,98] j : ℚ)/200

theorem axialHopLabel_injective : Function.Injective axialHopLabel := by
  intro a
  fin_cases a <;> decide +kernel

theorem axialHopLabel_axial_le (a : AxialHop) : (axialHopLabel a 0).natAbs ≤ 2 := by
  fin_cases a <;> decide +kernel

theorem axialHopWeightQ_nonneg (a : AxialHop) : 0 ≤ axialHopWeightQ a := by
  fin_cases a <;> decide +kernel

theorem axialHopWeightQ_eq_norm (a : AxialHop) :
    (axialHopWeightQ a : ℝ) = ‖Class49.tensor.coefficient (axialHopLabel a) 0 0‖ := by
  cases a with
  | none =>
    have h₀ : (0 : Index) ∉ Class49.frequencies := by decide +kernel
    have he : Class49.tensor.coefficient 0 0 0 = (33/20 : ℂ) := by
      simp only [TrigTensor.coefficient, Class49.tensor, ite_true, and_self, neg_eq_zero]
      have hs : (∑ g ∈ Class49.frequencies, ((if g = 0 then Class49.amplitude g else 0) +
          if g = 0 then conj (Class49.amplitude g) else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro g hg
        have hn : g ≠ 0 := fun he => h₀ (he ▸ hg)
        simp [hn]
      rw [hs]
      norm_num
    change ((33/20 : ℚ) : ℝ) = ‖Class49.tensor.coefficient 0 0 0‖
    rw [he]
    norm_num [norm_div]
  | some a =>
    obtain ⟨j,s⟩ := a
    have hn : (axialHopWeightQ (some (j,false)) : ℝ) = ‖Class49.weight j‖ := by
      fin_cases j <;> norm_num [axialHopWeightQ, Class49.weight,
        Complex.norm_def, Complex.normSq_apply]
    cases s
    · rw [axialHopLabel, ite_eq_right (by decide), Class49.coefficient_stored]
      exact hn
    · rw [axialHopLabel, ite_eq_left rfl, TrigTensor.coefficient_neg, Class49.coefficient_stored,
        Complex.norm_conj]
      exact hn

/-- The exact ℓ¹ sums of the axial Fourier groups are 2.3, .5, and .49. -/
theorem axialHopWeightQ_sum (r : ℤ) :
    (∑ a : AxialHop, if axialHopLabel a 0 = r then axialHopWeightQ a else 0) =
      axialHarmonicQ r.natAbs := by
  by_cases h : r.natAbs ≤ 2
  · have hcases : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [axialHarmonicQ, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    apply Finset.sum_eq_zero
    intro a _
    have hn : axialHopLabel a 0 ≠ r := fun he => h (by rw [← he]; exact axialHopLabel_axial_le a)
    exact ite_eq_right hn

def axialHopInput (n : Index) : AxialHop ↪ Index where
  toFun a := n - axialHopLabel a
  inj' _ _ h := axialHopLabel_injective (sub_right_inj.mp h)

private theorem mem_frequencies_iff (q : Index) :
    q ∈ Class49.frequencies ↔ ∃ i, Class49.freq i = q := by
  simp [Class49.frequencies]
  rfl

theorem outgoing_eq_map_axialHopInput (n : Index) :
    Class49.tensor.outgoing n = Finset.univ.map (axialHopInput n) := by
  ext m
  simp only [TrigTensor.outgoing, Class49.tensor, Finset.mem_insert, Finset.mem_union,
    Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and, mem_frequencies_iff]
  constructor
  · rintro (rfl | ⟨q,⟨j,rfl⟩,rfl⟩ | ⟨q,⟨j,rfl⟩,rfl⟩)
    · exact ⟨none, by simp [axialHopInput, axialHopLabel]⟩
    · exact ⟨some (j,true), by simp [axialHopInput, axialHopLabel, sub_neg_eq_add, add_comm]⟩
    · exact ⟨some (j,false), by simp [axialHopInput, axialHopLabel, sub_eq_add_neg, add_comm]⟩
  · rintro ⟨a,rfl⟩
    cases a with
    | none => exact Or.inl (by simp [axialHopInput, axialHopLabel])
    | some a =>
      obtain ⟨j,s⟩ := a
      cases s
      · exact Or.inr (Or.inr ⟨Class49.freq j, ⟨j,rfl⟩, by
          simp [axialHopInput, axialHopLabel, sub_eq_add_neg, add_comm]⟩)
      · exact Or.inr (Or.inl ⟨Class49.freq j, ⟨j,rfl⟩, by
          simp [axialHopInput, axialHopLabel, sub_neg_eq_add, add_comm]⟩)

end
end PeriodicAcoustic.Class59
