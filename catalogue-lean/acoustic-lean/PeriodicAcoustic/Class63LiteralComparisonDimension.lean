import PeriodicAcoustic.Class63FiniteCoreNormalization
import PeriodicAcoustic.Class63LiftFiniteEntries

/-! The source's balanced nonsingular lower comparison has positive
dimension equal to one copy of the disk. -/

noncomputable section

namespace PeriodicAcoustic.Class63

open Class59

abbrev lowerComparisonPositiveLabels (i : Fin 7) :=
  {j : FiniteLiftIndex (windowRow i) //
    0 < (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues j}

theorem finrank_lowerComparison_positive (i : Fin 7)
    (hNeg : {j | (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues j < 0}.ncard =
      (windowRow i).negativeCount)
    (hNz : ∀ j, (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues j ≠ 0) :
    Module.finrank ℂ (lowerComparisonPositiveLabels i → ℂ) =
      Module.finrank ℂ (FiniteCoreRows (transverseDisk (windowRow i))) := by
  classical
  let D := transverseDisk (windowRow i)
  let C := FiniteLiftIndex (windowRow i)
  let ν := (finiteComparisonMatrix_isHermitian (windowRow i) false).eigenvalues
  let E : lowerComparisonPositiveLabels i ≃ {j : C // ¬ν j < 0} :=
    { toFun := fun j => ⟨j.val,not_lt_of_ge j.property.le⟩
      invFun := fun j => ⟨j.val,lt_of_le_of_ne (le_of_not_gt j.property) (hNz j.val).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hCount : Fintype.card {j : C // ν j < 0} = (windowRow i).negativeCount :=
    (Set.fintypeCard_eq_ncard {j : C | ν j < 0}).trans hNeg
  have hSize : Fintype.card C = 8*D.card := by
    change Fintype.card (LiftRow × {m // m ∈ D}) = _
    simp [LiftRow]
  have hBalance : 8*D.card = 2*(windowRow i).negativeCount := by
    exact (transverseDisk_liftSize i).trans (windowRow_numeric i).2.2.2.1
  rw [Module.finrank_fintype_fun_eq_card,finrank_euclideanSpace,Fintype.card_congr E,
    Fintype.card_subtype_compl (fun j : C => ν j < 0),hCount,hSize]
  have hCore : Fintype.card (Fin 4 × {m // m ∈ D}) = 4*D.card := by simp
  change 8*D.card-(windowRow i).negativeCount = Fintype.card (Fin 4 × {m // m ∈ D})
  rw [hCore]
  omega

theorem abs_sub_windowMidpoint_le_radius (r : WindowRow) {e : ℝ}
    (he : e ∈ Set.Icc (r.lower : ℝ) (r.upper : ℝ)) :
    |e-(r.midpoint : ℝ)| ≤ (r.radius : ℝ) := by
  rw [abs_le]
  simp only [WindowRow.midpoint,WindowRow.radius,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  constructor
  · linarith only [he.1]
  · linarith only [he.2]

end PeriodicAcoustic.Class63
