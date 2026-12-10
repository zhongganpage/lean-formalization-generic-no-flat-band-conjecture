import PeriodicAcoustic.Class59HighComponentDecomposition

/-! A common lower bound for the four source line averages and the mean
passes to the entire high internal operator, including infinite components. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem transverseInner_mask_left (P : TransverseMode → Prop)
    (x u : TransverseBlockL2 V) :
    ⟪transverseBlockRestriction P x,transverseBlockRestriction P u⟫_ℂ =
      ⟪x,transverseBlockRestriction P u⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ _ hm]
  · rw [transverseBlockRestriction_of_not_mem _ u hm,inner_zero_right,inner_zero_right]

private theorem transverseInner_restriction_symmetric (P : TransverseMode → Prop)
    (x u : TransverseBlockL2 V) :
    ⟪transverseBlockRestriction P x,u⟫_ℂ = ⟪x,transverseBlockRestriction P u⟫_ℂ := by
  classical
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  by_cases hm : P m
  · rw [transverseBlockRestriction_of_mem _ x hm,transverseBlockRestriction_of_mem _ u hm]
  · rw [transverseBlockRestriction_of_not_mem _ x hm,transverseBlockRestriction_of_not_mem _ u hm,
      inner_zero_left,inner_zero_right]

private theorem transverseInner_re_fiber (P : Set TransverseMode) (x u : TransverseBlockL2 V) :
    (⟪x,transverseBlockRestriction (fun m => m ∈ P) u⟫_ℂ).re =
      ∑' m : P, (⟪x m,u m⟫_ℂ).re := by
  classical
  rw [tsum_subtype P (fun m : TransverseMode => (⟪x m,u m⟫_ℂ).re)]
  have h := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) x
    (transverseBlockRestriction (fun m => m ∈ P) u))
  refine h.tsum_eq.symm.trans ?_
  apply tsum_congr
  intro m
  change (⟪x m,transverseBlockRestriction (fun n => n ∈ P) u m⟫_ℂ).re = _
  by_cases hm : m ∈ P
  · rw [transverseBlockRestriction_of_mem _ _ hm,Set.indicator_of_mem hm]
  · rw [transverseBlockRestriction_of_not_mem _ _ hm,inner_zero_right,Complex.zero_re,
      Set.indicator_of_notMem hm]

private def highComponentSetoid (β : TransversePhase) (e : ℝ) : Setoid TransverseMode where
  r := highResonantComponent β e
  iseqv := ⟨fun _ => Relation.ReflTransGen.refl,highResonantComponent_symm,
    fun h₁ h₂ => h₁.trans h₂⟩

variable [CompleteSpace V]

theorem highComponent_pairing_ge (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (D G : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V)
    (hMean : ∀ v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseDiagonalBlock D v,v⟫_ℂ).re)
    (hLine : ∀ i v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseLineOperator i D A v,v⟫_ℂ).re)
    (m : TransverseMode) (u : TransverseBlockL2 V) :
    let v := transverseBlockRestriction (highResonantComponent β e m) u
    (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤ (⟪transverseMaterialOperator D A v,v⟫_ℂ).re := by
  let P := highResonantComponent β e m
  let v := transverseBlockRestriction P u
  have eqPair (T : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V)
      (h : transverseBlockRestriction P (transverseMaterialOperator D A v) =
        transverseBlockRestriction P (T v)) :
      ⟪transverseMaterialOperator D A v,v⟫_ℂ = ⟪T v,v⟫_ℂ := by
    have hh := congrArg (fun w => ⟪w,v⟫_ℂ) h
    change ⟪transverseBlockRestriction P (transverseMaterialOperator D A v),
      transverseBlockRestriction P u⟫_ℂ =
      ⟪transverseBlockRestriction P (T v),transverseBlockRestriction P u⟫_ℂ at hh
    rw [transverseInner_mask_left,transverseInner_mask_left] at hh
    exact hh
  change (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤ _
  rcases highComponent_compression_eq_mean_or_line β e he m D A with h | ⟨i,h⟩
  · rw [eqPair _ (h u)]
    exact hMean v
  · rw [eqPair _ (h u)]
    exact hLine i v

/-- The common line and mean lower bound holds on the entire component
part of the high compression. -/
theorem highInternalOperator_pairing_ge (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (D G : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V)
    (hMean : ∀ v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseDiagonalBlock D v,v⟫_ℂ).re)
    (hLine : ∀ i v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseLineOperator i D A v,v⟫_ℂ).re)
    (u : TransverseBlockL2 V) :
    let uHigh := transverseBlockRestriction (highTransverse β e) u
    (⟪transverseDiagonalBlock G uHigh,uHigh⟫_ℂ).re ≤ (⟪highInternalOperator β e D A u,u⟫_ℂ).re := by
  classical
  let S := highComponentSetoid β e
  let q : TransverseMode → Quotient S := Quotient.mk S
  let uHigh := transverseBlockRestriction (highTransverse β e) u
  let L := transverseDiagonalBlock G uHigh
  let R := highInternalOperator β e D A u
  let l (m : TransverseMode) := (⟪L m,uHigh m⟫_ℂ).re
  let r (m : TransverseMode) := (⟪R m,u m⟫_ℂ).re
  have hsL : HasSum l (⟪L,uHigh⟫_ℂ).re := Complex.reCLM.hasSum (lp.hasSum_inner L uHigh)
  have hsR : HasSum r (⟪R,u⟫_ℂ).re := Complex.reCLM.hasSum (lp.hasSum_inner R u)
  have hL := hsL.tsum_fiberwise q
  have hR := hsR.tsum_fiberwise q
  change (⟪L,uHigh⟫_ℂ).re ≤ (⟪R,u⟫_ℂ).re
  rw [← hL.tsum_eq,← hR.tsum_eq]
  apply hL.summable.tsum_le_tsum _ hR.summable
  intro c
  let P : Set TransverseMode := q ⁻¹' {c}
  let m₀ : TransverseMode := c.out
  have hm₀ : q m₀ = c := Quotient.out_eq c
  have hEq (m : P) : highResonantComponent β e m = (fun n => n ∈ P) := by
    funext n
    apply propext
    constructor
    · intro h
      exact (Quotient.sound (s := S) h).symm.trans m.property
    · intro h
      exact Quotient.exact (m.property.trans h.symm)
  have hEq₀ : highResonantComponent β e m₀ = (fun n => n ∈ P) := hEq ⟨m₀,hm₀⟩
  change (∑' m : P, l m) ≤ ∑' m : P, r m
  by_cases hHigh : highTransverse β e m₀
  · let v := transverseBlockRestriction (fun n => n ∈ P) u
    have hAll (m : P) : highTransverse β e m := by
      apply highResonantComponent_high hHigh
      rw [hEq₀]
      exact m.property
    have hL' : (∑' m : P, l m) = (⟪transverseDiagonalBlock G v,v⟫_ℂ).re := by
      rw [transverseInner_re_fiber]
      apply tsum_congr
      intro m
      dsimp only [l,L,uHigh,v]
      rw [transverseDiagonalBlock_apply,transverseDiagonalBlock_apply,
        transverseBlockRestriction_of_mem _ _ (hAll m),
        transverseBlockRestriction_of_mem _ _ m.property]
    have hR' : (∑' m : P, r m) = (⟪transverseMaterialOperator D A v,v⟫_ℂ).re := by
      rw [transverseInner_re_fiber]
      apply tsum_congr
      intro m
      dsimp only [r,R,v]
      rw [highInternalOperator_apply_of_high β e D A u m (hAll m),hEq m]
    rw [hL',hR']
    have h := highComponent_pairing_ge β e he D G A hMean hLine m₀ u
    simpa only [hEq₀] using h
  · have hAll (m : P) : ¬ highTransverse β e m := by
      intro hm
      apply hHigh
      apply highResonantComponent_high hm
      rw [hEq m]
      exact hm₀
    have hl (m : P) : l m = 0 := by
      dsimp only [l,uHigh]
      rw [transverseBlockRestriction_of_not_mem _ _ (hAll m),inner_zero_right,Complex.zero_re]
    have hr (m : P) : r m = 0 := by
      dsimp only [r,R]
      rw [highInternalOperator_apply_of_low β e D A u m (hAll m),inner_zero_left,Complex.zero_re]
    simp only [hl,hr,tsum_zero,le_refl]

/-- The high part retains the common gap, less the exact commutator's
residual charge. -/
theorem highMaterialOperator_pairing_ge (β : TransversePhase) (e : ℝ)
    (he : (comparisonCutoff : ℝ) ≤ e) (D G : V →L[ℂ] V) (A : Fin 5 → V →L[ℂ] V)
    (hMean : ∀ v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseDiagonalBlock D v,v⟫_ℂ).re)
    (hLine : ∀ i v, (⟪transverseDiagonalBlock G v,v⟫_ℂ).re ≤
      (⟪transverseLineOperator i D A v,v⟫_ℂ).re)
    (u : TransverseBlockL2 V) (hu : transverseBlockFreeDomain β u) :
    let uHigh := transverseBlockRestriction (highTransverse β e) u
    (⟪transverseDiagonalBlock G uHigh,uHigh⟫_ℂ).re -
      2*‖crossComponentCorrection β e A u‖*‖transverseBlockFreeApply β u hu-(e : ℂ) • u‖ ≤
      (⟪transverseMaterialOperator D A uHigh,uHigh⟫_ℂ).re := by
  let uHigh := transverseBlockRestriction (highTransverse β e) u
  have h := highMaterialOperator_eq_internal_add_cross β e D A u
  have hQ := congrArg (fun x => (⟪x,u⟫_ℂ).re) h
  change (⟪transverseBlockRestriction (highTransverse β e) (transverseMaterialOperator D A uHigh),u⟫_ℂ).re =
    (⟪highInternalOperator β e D A u+crossComponentOperator β e A u,u⟫_ℂ).re at hQ
  rw [transverseInner_restriction_symmetric,inner_add_left,Complex.add_re] at hQ
  have hLoc := highInternalOperator_pairing_ge β e he D G A hMean hLine u
  have hCross := (abs_le.mp (abs_crossComponent_commutator_pairing_le β e A u hu)).1
  change (⟪transverseDiagonalBlock G uHigh,uHigh⟫_ℂ).re - _ ≤ _
  linarith only [hQ,hLoc,hCross]

end PeriodicAcoustic.Class59
