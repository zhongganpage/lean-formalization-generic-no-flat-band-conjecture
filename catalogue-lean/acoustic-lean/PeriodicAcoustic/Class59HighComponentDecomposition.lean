import PeriodicAcoustic.Class59CrossComponentCommutator
import PeriodicAcoustic.Class59LineCompression

/-! The high compression splits exactly into its component restrictions and
the cross-component commutator. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem highResonantComponent_high {β : TransversePhase} {e : ℝ} {m n : TransverseMode}
    (hm : highTransverse β e m) (h : highResonantComponent β e m n) :
    highTransverse β e n := by
  induction h with
  | refl => exact hm
  | tail _ hEdge _ => exact hEdge.2.1

def highInternalOperator (β : TransversePhase) (e : ℝ)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  let P := transverseBlockRestriction (V := V) (highTransverse β e)
  P.comp ((transverseMaterialOperator D A).comp P) - crossComponentOperator β e A

theorem highMaterialOperator_eq_internal_add_cross (β : TransversePhase) (e : ℝ)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V) :
    transverseBlockRestriction (highTransverse β e)
        (transverseMaterialOperator D A (transverseBlockRestriction (highTransverse β e) u)) =
      highInternalOperator β e D A u + crossComponentOperator β e A u := by
  let v := transverseBlockRestriction (highTransverse β e)
    (transverseMaterialOperator D A (transverseBlockRestriction (highTransverse β e) u))
  change v = v - crossComponentOperator β e A u + crossComponentOperator β e A u
  exact (sub_add_cancel v _).symm

theorem highInternalOperator_apply_of_high (β : TransversePhase) (e : ℝ)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (m : TransverseMode) (hm : highTransverse β e m) :
    highInternalOperator β e D A u m =
      transverseMaterialOperator D A (transverseBlockRestriction (highResonantComponent β e m) u) m := by
  classical
  let P := highTransverse β e
  let C := highResonantComponent β e m
  have hSelf : C m := Relation.ReflTransGen.refl
  have hSplit (n : TransverseMode) (B : V →L[ℂ] V) :
      B (transverseBlockRestriction P u n) = B (transverseBlockRestriction C u n) +
        (if crossComponent β e m n then B else 0) (u n) := by
    by_cases hn : C n
    · have hHigh : P n := highResonantComponent_high hm hn
      have hCross : ¬ crossComponent β e m n := fun h => h.2.2 hn
      simp [transverseBlockRestriction_of_mem _ _ hn,
        transverseBlockRestriction_of_mem _ _ hHigh,hCross]
    · by_cases hHigh : P n
      · have hCross : crossComponent β e m n := ⟨hm,hHigh,hn⟩
        simp [transverseBlockRestriction_of_not_mem _ _ hn,
          transverseBlockRestriction_of_mem _ _ hHigh,hCross]
      · have hCross : ¬ crossComponent β e m n := fun h => hHigh h.2.1
        simp [transverseBlockRestriction_of_not_mem _ _ hn,
          transverseBlockRestriction_of_not_mem _ _ hHigh,hCross]
  change transverseBlockRestriction P (transverseMaterialOperator D A (transverseBlockRestriction P u)) m -
    crossComponentOperator β e A u m = transverseMaterialOperator D A (transverseBlockRestriction C u) m
  apply sub_eq_iff_eq_add.mpr
  rw [transverseBlockRestriction_of_mem _ _ hm,transverseMaterialOperator_apply,
    transverseMaterialOperator_apply,transverseBlockRestriction_of_mem _ _ hm,
    transverseBlockRestriction_of_mem _ _ hSelf,crossComponentOperator_apply,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hReverse :
      (crossComponentBlock β e i (A i) (m+resonantShift i)).adjoint =
        if crossComponent β e m (m+resonantShift i) then (A i).adjoint else 0 := by
    have hSwap : crossComponent β e (m+resonantShift i) m ↔
        crossComponent β e m (m+resonantShift i) := ⟨crossComponent_symm,crossComponent_symm⟩
    simp only [crossComponentBlock,add_sub_cancel_right,hSwap]
    split <;> simp
  rw [hSplit _ (A i),hSplit _ (A i).adjoint,hReverse]
  unfold crossComponentBlock
  abel

theorem highInternalOperator_apply_of_low (β : TransversePhase) (e : ℝ)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V)
    (m : TransverseMode) (hm : ¬ highTransverse β e m) :
    highInternalOperator β e D A u m = 0 := by
  have hForward (i : Fin 5) : ¬ crossComponent β e m (m-resonantShift i) := fun h => hm h.1
  have hBackward (i : Fin 5) : ¬ crossComponent β e (m+resonantShift i) m := fun h => hm h.2.1
  change transverseBlockRestriction (highTransverse β e)
      (transverseMaterialOperator D A (transverseBlockRestriction (highTransverse β e) u)) m -
    crossComponentOperator β e A u m = 0
  simp [transverseBlockRestriction_of_not_mem _ _ hm,crossComponentOperator_apply,
    crossComponentBlock,hForward,hBackward]

end PeriodicAcoustic.Class59
