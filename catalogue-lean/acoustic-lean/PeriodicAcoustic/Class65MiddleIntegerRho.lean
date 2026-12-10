import PeriodicAcoustic.Class65MiddleArchiveMassByCopy
import PeriodicAcoustic.Class65MiddleRotatedCaps

/-! The literal signed Laurent exterior cap is an integer sum with the
same-copy and opposite-copy grouping used by the archived verifier. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem frequencyBox_sum_eq_fin {R : Type*} [AddCommMonoid R] (f : TransverseIndex → R) :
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

private theorem middleFrequencyLabel_eq_zero (a : Fin 9) (b : Fin 5) :
    middleFrequencyLabel a b = 0 ↔ a = 4 ∧ b = 2 := by
  constructor
  · intro h
    have h₁ := congrFun h (0 : Fin 2)
    have h₂ := congrFun h (1 : Fin 2)
    change (a.val : ℤ)-4 = 0 at h₁
    change (b.val : ℤ)-2 = 0 at h₂
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    decide +kernel

private theorem signatures_eq_iff_copy_test (r : MiddleWindowRow) (m n : TransverseIndex)
    (i j : LiftRow) :
    r.liftRowSignature m i = r.liftRowSignature n j ↔
      (i.1 == j.1) = decide (r.energySide m = r.energySide n) := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases hm : 200*r.kineticNumerator m < r.midpointNumerator <;>
    by_cases hn : 200*r.kineticNumerator n < r.midpointNumerator <;>
      cases i <;> cases j <;> simp [liftRowSignature,energySide,hm,hn]

private theorem archivedCoefficientAbsBound_eq (i j : LiftRow) (a : Fin 9) (b : Fin 5) :
    gaussianCoefficientAbsBound (archivedRotatedCoefficient i j a b) =
      ((|((archivedRotatedNumerator i j a b).1)|+|((archivedRotatedNumerator i j a b).2)| : ℤ) : ℚ)/
        6689280000 := by
  let v := archivedRotatedNumerator i j a b
  change |(v.1 : ℚ)/6689280000|+|(v.2 : ℚ)/6689280000| =
    ((|v.1|+|v.2| : ℤ) : ℚ)/6689280000
  simp only [abs_div,abs_of_pos (by norm_num : (0 : ℚ) < 6689280000),← add_div,← Int.cast_abs,← Int.cast_add]

private theorem sameSignLaurentCap_eq_archiveTerm (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (m : TransverseIndex) (i j : LiftRow) (a : Fin 9) (b : Fin 5) :
    let q := middleFrequencyLabel a b
    let same := decide (r.energySide m = r.energySide (m-q))
    r.sameSignLaurentCap F m q i j =
      if m-q ∉ F then (archivedTermMass i j a b same : ℚ)/6689280000 else 0 := by
  intro q same
  have hOff : (i ≠ j ∨ q ≠ 0) ↔ ¬ (i = j ∧ a = 4 ∧ b = 2) := by
    rw [not_and_or,← middleFrequencyLabel_eq_zero]
  have hSignature : r.liftRowSignature m i = r.liftRowSignature (m-q) j ↔
      (i.1 == j.1) = same := signatures_eq_iff_copy_test r m (m-q) i j
  by_cases hExt : m-q ∉ F
  · rw [ite_eq_left hExt]
    have hPred : ((i ≠ j ∨ q ≠ 0) ∧ m-q ∉ F ∧
        r.liftRowSignature m i = r.liftRowSignature (m-q) j) ↔
        (i.1 == j.1) = same ∧ ¬(i = j ∧ a = 4 ∧ b = 2) := by
      exact ⟨fun h => ⟨hSignature.mp h.2.2,hOff.mp h.1⟩,
        fun h => ⟨hOff.mpr h.2,hExt,hSignature.mpr h.1⟩⟩
    unfold sameSignLaurentCap archivedTermMass
    by_cases h : (i.1 == j.1) = same ∧ ¬(i = j ∧ a = 4 ∧ b = 2)
    · rw [ite_eq_left (hPred.mpr h),ite_eq_left h]
      exact (congrArg gaussianCoefficientAbsBound (archivedRotatedCoefficient_exact i j a b)).trans
        (archivedCoefficientAbsBound_eq i j a b)
    · rw [ite_eq_right (fun hn => h (hPred.mp hn)),ite_eq_right h,Int.cast_zero,zero_div]
  · simp [sameSignLaurentCap,hExt]

def archiveExteriorRhoNumerator (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (m : TransverseIndex) (i : LiftRow) : ℤ :=
  -r.liftRowSignature m i*(archivedRotatedNumerator i i 4 2).1 +
    ∑ a : Fin 9, ∑ b : Fin 5,
      let q := middleFrequencyLabel a b
      if m-q ∉ F then archiveMassByCopy i a b (decide (r.energySide m = r.energySide (m-q))) else 0

theorem exteriorRho_eq_archiveNumerator (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (m : TransverseIndex) (i : LiftRow) :
    r.exteriorRho F m i = (r.archiveExteriorRhoNumerator F m i : ℚ)/6689280000 := by
  have hAtZero : rotatedLiftPotential 0 i i = archivedRotatedCoefficient i i 4 2 := by
    rw [← (middleFrequencyLabel_eq_zero (4 : Fin 9) (2 : Fin 5)).mpr ⟨rfl,rfl⟩]
    exact archivedRotatedCoefficient_exact i i 4 2
  have hSum (a : Fin 9) (b : Fin 5) :
      (∑ j : LiftRow, r.sameSignLaurentCap F m (middleFrequencyLabel a b) i j) =
        (((if m-middleFrequencyLabel a b ∉ F then archiveMassByCopy i a b
          (decide (r.energySide m = r.energySide (m-middleFrequencyLabel a b))) else 0) : ℤ) : ℚ)/6689280000 := by
    simp only [sameSignLaurentCap_eq_archiveTerm]
    split
    · simp only [← Finset.sum_div,← Int.cast_sum,archiveMassByCopy_exact]
    · simp only [Finset.sum_const_zero,Int.cast_zero,zero_div]
  have hTotal :
      (∑ j : LiftRow, ∑ q ∈ liftFrequencyBox, r.sameSignLaurentCap F m q i j) =
        (((∑ a : Fin 9, ∑ b : Fin 5,
          if m-middleFrequencyLabel a b ∉ F then archiveMassByCopy i a b
            (decide (r.energySide m = r.energySide (m-middleFrequencyLabel a b))) else 0) : ℤ) : ℚ)/6689280000 := by
    simp_rw [frequencyBox_sum_eq_fin]
    simp only [Int.cast_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => hSum a b)
  rw [exteriorRho,hAtZero,hTotal,archiveExteriorRhoNumerator]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,add_div]
  change _ + _ = _ + _
  rw [mul_div_assoc]
  rfl

end PeriodicAcoustic.Class65.MiddleWindowRow
