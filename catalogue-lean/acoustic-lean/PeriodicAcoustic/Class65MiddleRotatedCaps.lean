import PeriodicAcoustic.Class65MiddleRowCap
import PeriodicAcoustic.Class65MiddleAnnulusGeometry
import PeriodicAcoustic.Class65MiddleRotatedNumerators0
import PeriodicAcoustic.Class65MiddleRotatedNumerators1
import PeriodicAcoustic.Class65MiddleRotatedNumerators2
import PeriodicAcoustic.Class65MiddleRotatedNumerators3
import PeriodicAcoustic.Class65MiddleRotatedNumerators4
import PeriodicAcoustic.Class65MiddleRotatedNumerators5
import PeriodicAcoustic.Class65MiddleRotatedNumerators6
import PeriodicAcoustic.Class65MiddleRotatedNumerators7

/-! Exact integer evaluation of the archive's finite rotated coefficient
table and the literal fourteen-unit exterior row cap. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65

open Class63 Class59

theorem archivedRotatedCoefficient_exact (i j : LiftRow) (a : Fin 9) (b : Fin 5) :
    rotatedLiftPotential (middleFrequencyLabel a b) i j =
      archivedRotatedCoefficient i j a b := by
  rcases i with ⟨s,k⟩
  cases s <;> fin_cases k
  · exact rotatedNumerators0_exact j a b
  · exact rotatedNumerators1_exact j a b
  · exact rotatedNumerators2_exact j a b
  · exact rotatedNumerators3_exact j a b
  · exact rotatedNumerators4_exact j a b
  · exact rotatedNumerators5_exact j a b
  · exact rotatedNumerators6_exact j a b
  · exact rotatedNumerators7_exact j a b

theorem exists_middleFrequencyLabel_of_mem (q : TransverseIndex) (hq : q ∈ liftFrequencyBox) :
    ∃ (a : Fin 9) (b : Fin 5), middleFrequencyLabel a b = q := by
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  exact ⟨⟨x,Finset.mem_range.mp hx⟩,⟨y,Finset.mem_range.mp hy⟩,rfl⟩

private theorem liftFrequencyBox_sum_eq_fin {R : Type*} [AddCommMonoid R] (f : TransverseIndex → R) :
    (∑ q ∈ liftFrequencyBox, f q) = ∑ a : Fin 9, ∑ b : Fin 5, f (middleFrequencyLabel a b) := by
  let g (p : ℕ × ℕ) : TransverseIndex := ![(p.1 : ℤ)-4,(p.2 : ℤ)-2]
  have hInj : Set.InjOn g (↑((Finset.range 9).product (Finset.range 5)) : Set (ℕ × ℕ)) := by
    intro x _ y _ h
    have h₁ := congrFun h (0 : Fin 2)
    have h₂ := congrFun h (1 : Fin 2)
    change (x.1 : ℤ)-4 = (y.1 : ℤ)-4 at h₁
    change (x.2 : ℤ)-2 = (y.2 : ℤ)-2 at h₂
    exact Prod.ext (by omega) (by omega)
  change (∑ q ∈ ((Finset.range 9).product (Finset.range 5)).image g, f q) = _
  rw [Finset.sum_image hInj]
  calc
    _ = ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 5, f (g (a,b)) :=
      Finset.sum_product (Finset.range 9) (Finset.range 5) (fun p => f (g p))
    _ = ∑ a : Fin 9, ∑ b ∈ Finset.range 5, f (g (a.val,b)) :=
      (Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range 5, f (g (a,b))) 9).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact (Fin.sum_univ_eq_sum_range (fun b => f (g (a.val,b))) 5).symm

private def archivedRotatedEntryMass (i j : LiftRow) (a : Fin 9) (b : Fin 5) : ℤ :=
  let c := archivedRotatedNumerator i j a b
  |c.1|+|c.2|

private theorem archivedRotatedCoefficient_mass (i j : LiftRow) (a : Fin 9) (b : Fin 5) :
    gaussianCoefficientAbsBound (archivedRotatedCoefficient i j a b) =
      (archivedRotatedEntryMass i j a b : ℚ)/6689280000 := by
  let c := archivedRotatedNumerator i j a b
  change |(c.1 : ℚ)/6689280000|+|(c.2 : ℚ)/6689280000| =
    ((|c.1|+|c.2| : ℤ) : ℚ)/6689280000
  simp only [abs_div,abs_of_pos (by norm_num : (0 : ℚ) < 6689280000),← add_div,← Int.cast_abs,← Int.cast_add]

def archivedRotatedMassNumerator (i : LiftRow) : ℤ :=
  if i.1 then ![74818060800,32996620800,32996620800,74818060800] i.2
  else ![83381612800,20839603200,20839603200,83381612800] i.2

set_option maxHeartbeats 8000000 in
private theorem archivedRotatedEntryMass_sum (i : LiftRow) :
    (∑ j : LiftRow, ∑ a : Fin 9, ∑ b : Fin 5, archivedRotatedEntryMass i j a b) =
      archivedRotatedMassNumerator i := by
  rcases i with ⟨s,k⟩
  cases s <;> fin_cases k <;> decide +kernel

theorem rotatedLiftRowMass_eq_archived (i : LiftRow) :
    rotatedLiftRowMass i = (archivedRotatedMassNumerator i : ℚ)/6689280000 := by
  simp only [rotatedLiftRowMass,liftFrequencyBox_sum_eq_fin,archivedRotatedCoefficient_exact,
    archivedRotatedCoefficient_mass,← Finset.sum_div,← Int.cast_sum,archivedRotatedEntryMass_sum]

theorem rotatedLiftRowMass_lt_fourteen (i : LiftRow) : rotatedLiftRowMass i < 14 := by
  rw [rotatedLiftRowMass_eq_archived]
  rcases i with ⟨s,k⟩
  cases s <;> fin_cases k <;> decide +kernel

theorem MiddleWindowRow.exteriorRho_lt_fourteen (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (m : TransverseIndex) (i : LiftRow) :
    r.exteriorRho F m i < 14 :=
  (r.exteriorRho_le_rotatedLiftRowMass F m i).trans_lt (rotatedLiftRowMass_lt_fourteen i)

theorem MiddleWindowRow.mem_literalMiddleAnnulusCore_of_mem_window
    (r : MiddleWindowRow) (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (m : TransverseIndex) :
    m ∈ r.literalMiddleAnnulusCore ↔ r.annulusKeep m := by
  have hFields := List.all_eq_true.mp middleWindowRows_fieldsValid r hr
  have hBounds : 0 ≤ r.phaseCode ∧ r.phaseCode < 64 ∧ 0 < r.pad ∧ r.pad ≤ 23 := by
    simpa [MiddleWindowRow.fieldsValid,hInertia] using hFields
  exact r.mem_literalMiddleAnnulusCore m (upperHundredths_le_of_mem_middleWindow r hr)
    ⟨hBounds.1,hBounds.2.1⟩ hBounds.2.2.2 (fun i => (r.exteriorRho_lt_fourteen ∅ m i).le)

set_option maxRecDepth 4096 in
theorem MiddleWindowRow.pad_lt_exteriorWeight_of_outside_literal_core
    (r : MiddleWindowRow) (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (m : TransverseIndex) (i : LiftRow) (hExt : m ∉ r.literalMiddleAnnulusCore) :
    (r.pad : ℚ) < r.exteriorWeight r.literalMiddleAnnulusCore m i :=
by
  apply r.pad_lt_exteriorWeight_of_not_annulusKeep r.literalMiddleAnnulusCore m i
  intro hm
  exact hExt ((r.mem_literalMiddleAnnulusCore_of_mem_window hr hInertia m).mpr hm)

end PeriodicAcoustic.Class65
