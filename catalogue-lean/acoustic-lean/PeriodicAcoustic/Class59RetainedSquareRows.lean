import PeriodicAcoustic.Class59OuterSquareRetention

/-! The stored eight-row factors agree with the literal positive outer
square rows on every finite axial support covering their inputs. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class59

/-- Each retained noncentral output has the exact signed outer weight. -/
theorem retainedSquareWeight_eq_outerSquareWeight (a : Fin 3) (r : Fin 4) (hr : r ≠ 0)
    (s : Bool) (y : Class43.TransverseCell) :
    retainedSquareWeight a (r,s) y = outerSquareWeight a (r.val : ℤ) y := by
  simp [retainedSquareWeight, hr, outerSquareWeight, axialMomentumReal]

private theorem retainedSquareRow_sameSide (a : Fin 3) (r : Fin 4) (hr : r ≠ 0)
    (n : Fin 4) (s : Bool) (y : Class43.TransverseCell) :
    retainedSquareRow a (r,s) y (n,s) =
      if n = 0 then 0 else outerSquareRowValue a s y (r.val : ℤ) (n.val : ℤ) := by
  have hPos : 0 < (retainedSquareDegree a : ℤ) := by
    fin_cases a <;> norm_num [retainedSquareDegree]
  by_cases hn : n = 0
  · subst n
    simp [retainedSquareRow, Ne.symm hr]
  by_cases h : n = r
  · subst n
    have hShift : (r.val : ℤ) ≠ (r.val : ℤ)+(retainedSquareDegree a : ℤ) := by omega
    simp [retainedSquareRow, outerSquareRowValue, hr, hShift]
  have hCast : (r.val : ℤ) ≠ (n.val : ℤ) := by
    intro he
    exact h (Fin.ext (by exact_mod_cast he.symm))
  have hShift : (r.val : ℤ) = (n.val : ℤ)+(retainedSquareDegree a : ℤ) ↔
      n.val+retainedSquareDegree a = r.val := by
    constructor
    · intro he
      exact_mod_cast he.symm
    · intro he
      exact_mod_cast he.symm
  simp [retainedSquareRow, outerSquareRowValue, hn, h, hCast, hShift]

private theorem retainedSquareRow_otherSide (a : Fin 3) (r n : Fin 4)
    (s t : Bool) (h : t ≠ s) (y : Class43.TransverseCell) :
    retainedSquareRow a (r,s) y (n,t) = 0 := by
  have hne : (n,t) ≠ (r,s) := fun he => h (congrArg Prod.snd he)
  simp [retainedSquareRow,hne,h]

private theorem retainedSquareRow_apply_eq_three (a : Fin 3) (r : Fin 4) (hr : r ≠ 0)
    (s : Bool) (y : Class43.TransverseCell) (u : ℤ → ℂ) :
    (∑ i : RetainedRow, retainedSquareRow a (r,s) y i*u (retainedLabel i)) =
      ∑ n ∈ ({1,2,3} : Finset ℤ), outerSquareRowValue a s y (r.val : ℤ) n*u (outerLabel s n) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ n : Fin 4, if n = 0 then 0 else
        outerSquareRowValue a s y (r.val : ℤ) (n.val : ℤ)*u (outerLabel s (n.val : ℤ)) := by
      apply Finset.sum_congr rfl
      intro n _
      cases s <;> by_cases hn : n = 0 <;>
        simp [retainedSquareRow_sameSide a r hr,
          retainedSquareRow_otherSide, retainedLabel, reflectedRow, outerLabel, hn]
    _ = _ := by
      rw [Fin.sum_univ_four]
      norm_num [Fin.ext_iff, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, add_assoc]

/-- Extension by zero on the other outer rows preserves the sum of the
actual retained stencil applied at the given output. -/
theorem retainedSquareRow_apply_eq_outerSquare_on_positiveLabels
    (a : Fin 3) (r : Fin 4) (hr : r ≠ 0) (s : Bool) (y : Class43.TransverseCell)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (hCore : ({1,2,3} : Finset ℤ) ⊆ S) (u : ℤ → ℂ) :
    (∑ i : RetainedRow, retainedSquareRow a (r,s) y i*u (retainedLabel i)) =
      ∑ n ∈ S, outerSquareRowValue a s y (r.val : ℤ) n*u (outerLabel s n) := by
  rw [retainedSquareRow_apply_eq_three a r hr s y u]
  apply Finset.sum_subset hCore
  intro n hn hnCore
  have hn' := hS n hn
  have hr' : (r.val : ℤ) < 4 := by exact_mod_cast r.isLt
  have hLarge : 4 ≤ n := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hnCore
    omega
  have hd : 0 ≤ (retainedSquareDegree a : ℤ) := Int.natCast_nonneg _
  have h₀ : (r.val : ℤ) ≠ n := by omega
  have h₁ : (r.val : ℤ) ≠ n+(retainedSquareDegree a : ℤ) := by omega
  simp [outerSquareRowValue,h₀,h₁]

end PeriodicAcoustic.Class59
