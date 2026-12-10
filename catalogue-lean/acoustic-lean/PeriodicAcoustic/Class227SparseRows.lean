import PeriodicAcoustic.Class227Grid

/-! A small coordinate envelope contains every nonzero exact matrix entry. -/

open UnitAddTorus

namespace PeriodicAcoustic.Inertia.R159

open Class49 Class52
open private axialEntryOutputs angularEntryOutputs from PeriodicAcoustic.Class227IntegerMatrix

def class227CoordinateEnvelope (r t : Index) : Prop :=
  ∀ j : Fin 3, |r j - t j| ≤ 2

private theorem class227Stencil_offset_bound (j : Fin 5) (i : Fin 3)
    (p : Index × (ℤ × ℤ)) (hp : p ∈ gaussianSquareStencil j) :
    0 ≤ p.1 i ∧ p.1 i ≤ 2 := by
  have h : (gaussianSquareStencil j).all
      (fun x => decide (0 ≤ x.1 i ∧ x.1 i ≤ 2)) = true := by
    fin_cases j <;> fin_cases i <;> decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)

private theorem class227Envelope_of_common_stencil (r t : Index) (j : Fin 5) (l : Index)
    (h : l ∈ axialEntryOutputs j r t) : class227CoordinateEnvelope r t := by
  obtain ⟨hr, ht⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp h).1
  obtain ⟨p, hp, hp'⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  obtain ⟨q, hq, hq'⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  intro i
  have hpa := class227Stencil_offset_bound j i p hp
  have hqa := class227Stencil_offset_bound j i q hq
  have hEq := congrFun (hp'.trans hq'.symm) i
  simp only [Pi.add_apply] at hEq
  exact abs_le.mpr (by omega)

private theorem class227AngularStep_span (r t l : Index)
    (hr : r = l ∨ r = l-angularAxialStep) (ht : t = l ∨ t = l-angularAxialStep) :
    class227CoordinateEnvelope r t := by
  intro i
  have hi : 0 ≤ angularAxialStep i ∧ angularAxialStep i ≤ 1 := by
    fin_cases i <;> decide +kernel
  rcases hr with hs | hs <;> rcases ht with hu | hu <;>
    rw [hs,hu] <;> simp only [Pi.sub_apply, sub_self, abs_zero]
  · decide
  · exact abs_le.mpr (by omega)
  · exact abs_le.mpr (by omega)
  · decide

private theorem class227Angular_eq_zero (s : ℤ) (r t : Index)
    (h : ¬ class227CoordinateEnvelope r t) :
    class227ScaledAngular s r t = 0 := by
  unfold class227ScaledAngular
  apply Finset.sum_eq_zero
  intro l hl
  have hr : r = l ∨ r = l-angularAxialStep := by
    rcases Finset.mem_insert.mp (Finset.mem_filter.mp hl).1 with hs | hs
    · exact Or.inl hs.symm
    · have hs' := Finset.mem_singleton.mp hs
      exact Or.inr (by rw [hs', add_sub_cancel_right])
  have ht : ¬ (t = l ∨ t = l-angularAxialStep) := fun ht =>
    h (class227AngularStep_span r t l hr ht)
  push Not at ht
  simp [class227AngularAmplitudeInt, ht.1, ht.2]

theorem class227IntegerEntry_eq_zero_outside_envelope (s : ℤ) (r t : Index)
    (h : ¬ class227CoordinateEnvelope r t) :
    class227IntegerEntry s r t = (0,0) := by
  have hrt : r ≠ t := by
    intro hEq
    subst t
    apply h
    intro i
    simp
  have hempty (j : Fin 5) : axialEntryOutputs j r t = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun l hl => h (class227Envelope_of_common_stencil r t j l hl)
  simp [class227IntegerEntry, class227ScaledAxial, hempty, hrt, class227Angular_eq_zero s r t h]

theorem class227GridIntegerMatrix_eq_zero_outside_envelope (s : ℤ) (i j : Fin 1500)
    (h : ¬ class227CoordinateEnvelope (class227GridIndex i) (class227GridIndex j)) :
    class227GridIntegerMatrix s i j = (0,0) := by
  have hij : i ≠ j := by
    intro hEq
    subst j
    apply h
    intro d
    simp
  simp [class227GridIntegerMatrix, hij,
    class227IntegerEntry_eq_zero_outside_envelope s _ _ h]

end PeriodicAcoustic.Inertia.R159
