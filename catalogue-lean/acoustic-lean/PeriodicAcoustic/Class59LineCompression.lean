import PeriodicAcoustic.Class59FourierBlockShift

/-! Internal component restrictions are exact compressions of line averages
in transverse Fourier coordinates. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def transverseBlockRestriction (P : TransverseMode → Prop) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V := by
  classical
  exact transverseBlockShift 0 (fun m => if P m then ContinuousLinearMap.id ℂ V else 0)
    1 (fun m => by split <;> simp [ContinuousLinearMap.norm_id_le])

theorem transverseBlockRestriction_of_mem (P : TransverseMode → Prop)
    (u : TransverseBlockL2 V) {m : TransverseMode} (hm : P m) :
    transverseBlockRestriction P u m = u m := by
  classical
  simp [transverseBlockRestriction,hm]

theorem transverseBlockRestriction_of_not_mem (P : TransverseMode → Prop)
    (u : TransverseBlockL2 V) {m : TransverseMode} (hm : ¬ P m) :
    transverseBlockRestriction P u m = 0 := by
  classical
  simp [transverseBlockRestriction,hm]

def transverseDiagonalBlock (D : V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseBlockShift 0 (fun _ => D) ‖D‖ (fun _ => le_rfl)

@[simp] theorem transverseDiagonalBlock_apply (D : V →L[ℂ] V)
    (u : TransverseBlockL2 V) (m : TransverseMode) :
    transverseDiagonalBlock D u m = D (u m) := by
  simp [transverseDiagonalBlock]

variable [CompleteSpace V]

def transverseMaterialForward (i : Fin 5) (A : V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseBlockShift (resonantShift i) (fun _ => A) ‖A‖ (fun _ => le_rfl)

def transverseMaterialOperator (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseDiagonalBlock D + ∑ i, (transverseMaterialForward i (A i) +
    star (transverseMaterialForward i (A i)))

theorem transverseMaterialOperator_apply (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V)
    (u : TransverseBlockL2 V) (m : TransverseMode) :
    transverseMaterialOperator D A u m = D (u m) + ∑ j,
      (A j (u (m-resonantShift j)) + (A j).adjoint (u (m+resonantShift j))) := by
  simp only [transverseMaterialOperator,add_apply,lp.coeFn_add,Pi.add_apply,
    sum_apply,lp.coeFn_sum,Finset.sum_apply,transverseDiagonalBlock_apply,
    ContinuousLinearMap.star_eq_adjoint,transverseMaterialForward,transverseBlockShift_apply,
    transverseBlockShift_adjoint_apply]

def transverseLineOperator (i : Fin 5) (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) :
    TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  transverseMaterialOperator D (fun j => if shiftDet i j = 0 then A j else 0)

private theorem lineDet_at_add (i j : Fin 5) (m : TransverseMode) :
    lineDet i m (m+resonantShift j) = shiftDet i j := by
  simp only [lineDet,shiftDet,Pi.add_apply]
  ring

private theorem lineDet_at_sub (i j : Fin 5) (m : TransverseMode) :
    lineDet i m (m-resonantShift j) = -shiftDet i j := by
  simp only [lineDet,shiftDet,Pi.sub_apply]
  ring

private theorem resonantShift_ne_zero (i : Fin 5) : resonantShift i ≠ 0 := by
  have h : ∀ j : Fin 5, resonantShift j 0 ≠ 0 ∨ resonantShift j 1 ≠ 0 := by decide +kernel
  intro hi
  rcases h i with h0 | h1
  · exact h0 (congrFun hi 0)
  · exact h1 (congrFun hi 1)

theorem transverseMaterial_compression_eq_line (P : TransverseMode → Prop)
    (i : Fin 5) (hLine : ∀ m n, P m → P n → lineDet i m n = 0)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V) :
    transverseBlockRestriction P (transverseMaterialOperator D A (transverseBlockRestriction P u)) =
      transverseBlockRestriction P (transverseLineOperator i D A (transverseBlockRestriction P u)) := by
  classical
  apply lp.ext
  funext m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm,transverseBlockRestriction_of_mem _ _ hm]
    unfold transverseLineOperator
    rw [transverseMaterialOperator_apply,transverseMaterialOperator_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hDet : shiftDet i j = 0
    · simp [hDet]
    · have hmSub : ¬ P (m-resonantShift j) := by
        intro hn
        exact hDet (neg_eq_zero.mp ((lineDet_at_sub i j m).symm.trans (hLine m _ hm hn)))
      have hmAdd : ¬ P (m+resonantShift j) := by
        intro hn
        exact hDet ((lineDet_at_add i j m).symm.trans (hLine m _ hm hn))
      simp [hDet,transverseBlockRestriction_of_not_mem _ _ hmSub,
        transverseBlockRestriction_of_not_mem _ _ hmAdd]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm,transverseBlockRestriction_of_not_mem _ _ hm]

theorem transverseMaterial_compression_eq_mean (P : TransverseMode → Prop)
    (m₀ : TransverseMode) (hSingle : ∀ m, P m → m = m₀)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) (u : TransverseBlockL2 V) :
    transverseBlockRestriction P (transverseMaterialOperator D A (transverseBlockRestriction P u)) =
      transverseBlockRestriction P (transverseDiagonalBlock D (transverseBlockRestriction P u)) := by
  classical
  apply lp.ext
  funext m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm,transverseBlockRestriction_of_mem _ _ hm,
      transverseMaterialOperator_apply,transverseDiagonalBlock_apply]
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro j _
    have hmSub : ¬ P (m-resonantShift j) := by
      intro hn
      exact resonantShift_ne_zero j (by
        have h := (hSingle _ hn).trans (hSingle _ hm).symm
        simpa only [sub_sub_cancel,sub_self] using congrArg (fun x => m-x) h)
    have hmAdd : ¬ P (m+resonantShift j) := by
      intro hn
      exact resonantShift_ne_zero j (add_left_cancel
        (((hSingle _ hn).trans (hSingle _ hm).symm).trans (add_zero m).symm))
    simp [transverseBlockRestriction_of_not_mem _ _ hmSub,
      transverseBlockRestriction_of_not_mem _ _ hmAdd]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm,transverseBlockRestriction_of_not_mem _ _ hm]

/-- Every component compression is the compression of either the full mean
or one of the four source line averages. -/
theorem highComponent_compression_eq_mean_or_line (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (m : TransverseMode)
    (D : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V) :
    let P := highResonantComponent β e m
    (∀ u, transverseBlockRestriction P (transverseMaterialOperator D A (transverseBlockRestriction P u)) =
        transverseBlockRestriction P (transverseDiagonalBlock D (transverseBlockRestriction P u))) ∨
    ∃ i : Fin 5, ∀ u,
      transverseBlockRestriction P (transverseMaterialOperator D A (transverseBlockRestriction P u)) =
        transverseBlockRestriction P (transverseLineOperator i D A (transverseBlockRestriction P u)) := by
  rcases highResonantComponent_singleton_or_line β e he m with hSingle | ⟨i,hLine⟩
  · exact Or.inl (transverseMaterial_compression_eq_mean _ m hSingle D A)
  · exact Or.inr ⟨i,transverseMaterial_compression_eq_line _ i hLine D A⟩

end PeriodicAcoustic.Class59
