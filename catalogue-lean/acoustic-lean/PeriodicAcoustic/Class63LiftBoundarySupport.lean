import PeriodicAcoustic.Class63LiftPivotOrder

/-! A structurally absent edge has exactly zero entry in both literal
closed-panel comparison matrices. -/

open scoped BigOperators

namespace PeriodicAcoustic.Class63

set_option maxRecDepth 4000 in
theorem sparseBoundaryGramEntry_zero_of_no_common_target (r : WindowRow) (I J : FiniteLiftIndex r)
    (h : ¬ (commonExteriorLiftTargets r I J).Nonempty) :
    sparseBoundaryGramEntry (transverseDisk r) (I.1,I.2) (J.1,J.2) = 0 := by
  unfold sparseBoundaryGramEntry
  apply Finset.sum_eq_zero
  intro t _
  apply Finset.sum_eq_zero
  intro n hn
  change liftedPotentialCoefficient (I.2-n) I.1 t*star (liftedPotentialCoefficient (J.2-n) J.1 t) = 0
  by_cases hz : liftedPotentialCoefficient (I.2-n) I.1 t = 0
  · rw [hz,zero_mul]
  · have hz' : liftedPotentialCoefficient (J.2-n) J.1 t = 0 := by
      by_contra hnz
      apply h
      refine ⟨(n,t),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,Finset.mem_univ _⟩,?_⟩⟩
      change liftedPotentialCoefficient (I.2-n) I.1 t ≠ 0 ∧ liftedPotentialCoefficient (J.2-n) J.1 t ≠ 0
      exact ⟨hz,hnz⟩
    simp [hz']

theorem sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) (hne : I ≠ J) (hEdge : ¬ liftUnionEdge r I J) :
    sparseFiniteComparisonEntry r upper I J = 0 := by
  have hn : ¬ (liftedPotentialCoefficient (I.2-J.2) I.1 J.1 ≠ 0 ∨
      liftFreeEdge I J ∨ (commonExteriorLiftTargets r I J).Nonempty) := fun h => hEdge ⟨hne,h⟩
  obtain ⟨hP,hRest⟩ := not_or.mp hn
  obtain ⟨hF,hG⟩ := not_or.mp hRest
  have hP' := not_ne_iff.mp hP
  have hF' : ¬ ((I.2.val : TransverseIndex) = J.2.val ∧ I.1.2 = J.1.2 ∧ I.1.1 ≠ J.1.1) :=
    fun h => hF ⟨Subtype.ext h.1,h.2⟩
  unfold sparseFiniteComparisonEntry liftedFourierEntry
  dsimp only
  rw [hP',ite_eq_right hF',ite_eq_right hne,sparseBoundaryGramEntry_zero_of_no_common_target r I J hG]
  simp

theorem finiteComparisonEntry_eq_zero_of_not_liftUnionEdge (r : WindowRow) (upper : Bool)
    (I J : FiniteLiftIndex r) (hne : I ≠ J) (hEdge : ¬ liftUnionEdge r I J) :
    finiteComparisonEntry r upper I J = 0 := by
  rw [← sparseFiniteComparisonEntry_eq]
  exact sparseFiniteComparisonEntry_eq_zero_of_not_liftUnionEdge r upper I J hne hEdge

end PeriodicAcoustic.Class63
