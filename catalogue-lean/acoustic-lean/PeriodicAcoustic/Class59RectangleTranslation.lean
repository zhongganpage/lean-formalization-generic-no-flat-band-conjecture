import PeriodicAcoustic.Class59RectangleNegativeDirection

/-! A reciprocal-lattice translate gives the same negative component
direction at any real transverse phase. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

private abbrev RectangleBlocks := TransverseBlockL2 (EuclideanSpace ℂ RetainedRow)

private def rectangleBlockTranslate (k : TransverseMode) : RectangleBlocks →L[ℂ] RectangleBlocks :=
  transverseBlockShift (-k) (fun _ => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ RetainedRow)) 1
    (fun _ => ContinuousLinearMap.norm_id_le)

private theorem rectangleBlockTranslate_apply (k m : TransverseMode) (u : RectangleBlocks) :
    rectangleBlockTranslate k u m = u (m+k) := by
  simp [rectangleBlockTranslate]

private theorem rectangleBlockTranslate_inner (k : TransverseMode) (u v : RectangleBlocks) :
    ⟪rectangleBlockTranslate k u,rectangleBlockTranslate k v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  simp only [rectangleBlockTranslate_apply]
  exact (Equiv.addRight k).tsum_eq (fun m => ⟪u m,v m⟫_ℂ)

private theorem rectangleBlockTranslate_comm (k : TransverseMode) (u : RectangleBlocks) :
    retainedFourierOperator (rectangleBlockTranslate k u) =
      rectangleBlockTranslate k (retainedFourierOperator u) := by
  apply lp.ext
  funext m
  simp only [retainedFourierOperator,rectangleBlockTranslate_apply,transverseMaterialOperator_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show m-resonantShift j+k = m+k-resonantShift j by abel,
    show m+resonantShift j+k = m+k+resonantShift j by abel]

private theorem translated_sine_supported (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) (m : TransverseMode) :
    let k : TransverseMode := fun i => ⌊β i⌋
    ¬ highResonantComponent β e (rectangleMode (-8) 0-k) m →
      rectangleBlockTranslate k sineRectangleTrial m = 0 := by
  let k : TransverseMode := fun i => ⌊β i⌋
  change ¬ highResonantComponent β e (rectangleMode (-8) 0-k) m → _
  intro hm
  rw [rectangleBlockTranslate_apply]
  apply rectangleTrial_zero_outside
  intro hRect
  have h := (mem_rectangleLabels (m+k)).mp hRect
  have hMode : rectangleMode ((m+k) 0) ((m+k) 1) = m+k := by
    funext j
    fin_cases j <;> rfl
  apply hm
  have hC := rectangleTranslated_highResonantComponent β e he _ _ ⟨h.1,h.2.1⟩ h.2.2
  change highResonantComponent β e (rectangleMode (-8) 0-k)
    (rectangleMode ((m+k) 0) ((m+k) 1)-k) at hC
  rwa [hMode,add_sub_cancel_right] at hC

/-- The fixed-label claim uses the fundamental phase cell. The translated
version of the same negative direction holds for every real phase. -/
theorem exists_negative_translatedRectangleComponent (β : TransversePhase) (e : ℝ)
    (he : e ≤ (diskWidth : ℝ)) :
    let k : TransverseMode := fun i => ⌊β i⌋
    let P := highResonantComponent β e (rectangleMode (-8) 0-k)
    ∃ u : RectangleBlocks, (∀ m, ¬ P m → u m = 0) ∧
      (⟪u,transverseBlockRestriction P
        (retainedFourierOperator (transverseBlockRestriction P u))⟫_ℂ).re < 0 := by
  let k : TransverseMode := fun i => ⌊β i⌋
  let P := highResonantComponent β e (rectangleMode (-8) 0-k)
  let u := rectangleBlockTranslate k sineRectangleTrial
  have hSupp (m : TransverseMode) (hm : ¬ P m) : u m = 0 :=
    translated_sine_supported β e he m hm
  refine ⟨u,hSupp,?_⟩
  have hMask : transverseBlockRestriction P u = u := by
    apply lp.ext
    funext m
    by_cases hm : P m
    · exact transverseBlockRestriction_of_mem _ _ hm
    · rw [transverseBlockRestriction_of_not_mem _ _ hm,hSupp m hm]
  rw [hMask]
  have hPair : ⟪u,transverseBlockRestriction P (retainedFourierOperator u)⟫_ℂ =
      ⟪u,retainedFourierOperator u⟫_ℂ := by
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro m
    by_cases hm : P m
    · rw [transverseBlockRestriction_of_mem _ _ hm]
    · rw [hSupp m hm,inner_zero_left,inner_zero_left]
  rw [hPair]
  dsimp only [u]
  rw [rectangleBlockTranslate_comm,rectangleBlockTranslate_inner]
  exact sineRectangleTrial_pairing_neg

end PeriodicAcoustic.Class59
