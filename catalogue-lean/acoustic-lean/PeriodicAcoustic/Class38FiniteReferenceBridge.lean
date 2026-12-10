import PeriodicAcoustic.Class38FiniteReferenceEdges

/-! Exact equality of the full weak form with the diagonal reference plus
the bounded finite bridge, on the axial-zero complement. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem sum_diag_add_off {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ι → ℂ) :
    (∑ i, ∑ j, F i j) = (∑ i, F i i) + (∑ i, ∑ j, if i = j then 0 else F i j) := by
  have hrow (i : ι) : (∑ j, F i j) = F i i + ∑ j, if i = j then 0 else F i j := by
    calc
      _ = ∑ j, ((if i = j then F i j else 0)+(if i = j then 0 else F i j)) := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  simp_rw [hrow,Finset.sum_add_distrib]

private theorem inner_sub_finiteReferenceDiagonalPairing_eq_off (N : ℕ)
    (T : formGraph 0 →L[ℂ] formGraph 0) (v u : formGraph 0)
    (hv : axialProjection 0 v = 0) (hu : axialProjection 0 u = 0) :
    inner ℂ v (T u)-finiteReferenceDiagonalPairing N T v u =
      ∑ i : FiniteReferenceBlock N, ∑ j : FiniteReferenceBlock N,
        if i = j then 0 else inner ℂ (finiteReferenceGraphProjection N i v) (T (finiteReferenceGraphProjection N j u)) := by
  classical
  have hv' : (∑ i : FiniteReferenceBlock N, finiteReferenceGraphProjection N i v) = v := by
    rw [sum_finiteReferenceGraphProjection,hv,sub_zero]
  have hu' : (∑ i : FiniteReferenceBlock N, finiteReferenceGraphProjection N i u) = u := by
    rw [sum_finiteReferenceGraphProjection,hu,sub_zero]
  conv_lhs =>
    congr
    · rw [← hv',← hu',map_sum,sum_inner]
      simp only [inner_sum]
  rw [sum_diag_add_off]
  unfold finiteReferenceDiagonalPairing
  rw [add_sub_cancel_left]

private theorem finiteReferenceGraphProjection_project_trace (N J : ℕ) (i : ℤ) (v : formGraph 0)
    (hv : axialBandGraphProjection 0 v = 0) :
    finiteReferenceGraphProjection N i (axialBandGraphProjection J v) =
      ∑ r ∈ finiteReferenceTraceRows J, if finiteReferenceLabel N r = i then axialProjection r v else 0 := by
  rw [← sum_finiteReferenceTraceRows_projection J v hv,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : finiteReferenceLabel N r = i
  · rw [ite_eq_left hr,← hr,finiteReferenceGraphProjection_axialProjection_same]
  · rw [ite_eq_right hr,finiteReferenceGraphProjection_axialProjection_commute,
      finiteReferenceGraphProjection_axialProjection_other N hr]

private theorem finiteReferenceDiagonalPairing_band_eq (N J : ℕ)
    (T : formGraph 0 →L[ℂ] formGraph 0) (v u : formGraph 0)
    (hv : axialBandGraphProjection 0 v = 0) (hu : axialBandGraphProjection 0 u = 0) :
    finiteReferenceDiagonalPairing N T (axialBandGraphProjection J v) (axialBandGraphProjection J u) =
      ∑ m ∈ finiteReferenceTraceRows J, ∑ r ∈ finiteReferenceTraceRows J,
        if finiteReferenceLabel N m = finiteReferenceLabel N r then
          inner ℂ (axialProjection r v) (T (axialProjection m u)) else 0 := by
  classical
  let R := finiteReferenceTraceRows J
  let F (i : FiniteReferenceBlock N) (m r : ℤ) := inner ℂ
    (if finiteReferenceLabel N r = i then axialProjection r v else 0)
    (T (if finiteReferenceLabel N m = i then axialProjection m u else 0))
  have hentry (m r : ℤ) (hm : m ∈ R) : (∑ i, F i m r) =
      if finiteReferenceLabel N m = finiteReferenceLabel N r then
        inner ℂ (axialProjection r v) (T (axialProjection m u)) else 0 := by
    let i : FiniteReferenceBlock N := ⟨finiteReferenceLabel N m,
      finiteReferenceLabel_mem (mem_finiteReferenceTraceRows.mp hm).1⟩
    rw [Finset.sum_eq_single i]
    · by_cases h : finiteReferenceLabel N m = finiteReferenceLabel N r <;> simp [F,i,h,eq_comm]
    · intro j _ hj
      have h : finiteReferenceLabel N m ≠ (j : ℤ) := fun he => hj (Subtype.ext he.symm)
      simp [F,h]
    · simp
  calc
    _ = ∑ i : FiniteReferenceBlock N, ∑ m ∈ R, ∑ r ∈ R, F i m r := by
      unfold finiteReferenceDiagonalPairing
      simp only [finiteReferenceGraphProjection_project_trace N J _ v hv,
        finiteReferenceGraphProjection_project_trace N J _ u hu,map_sum,inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro m _
      rw [sum_inner]
    _ = ∑ m ∈ R, ∑ r ∈ R, ∑ i, F i m r := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r _ => hentry m r hm

/-- The exact off-diagonal weak form of a finite-degree axial profile
is the signed, ordered finite sum on the rows `[-(N+M),N+M]`. -/
theorem stationaryField_finiteReferenceDiagonalPairing_add_bridge
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {M : ℕ} (hdegree : AxialProfileDegree M α) (N : ℕ)
    (v u : formGraph 0) (hv : axialBandGraphProjection 0 v = 0) (hu : axialBandGraphProjection 0 u = 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    finiteReferenceDiagonalPairing N T v u +
      inner ℂ (formGraphValue 0 v) (finiteAxialBridge α hα s (finiteReferenceEdges N M) (formGraphValue 0 u)) =
      inner ℂ v (T u) := by
  classical
  dsimp only
  let T := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
  let C := axialBandGraphProjection (N+M)
  let R := finiteReferenceTraceRows (N+M)
  let V := formGraphValue 0
  let D := finiteReferenceEdges N M
  let F (m r : ℤ) := inner ℂ (axialProjection r v) (T (axialProjection m u))
  have hv₀ := (axialProjection_zero_eq_axialBandGraphProjection_zero v).trans hv
  have hu₀ := (axialProjection_zero_eq_axialBandGraphProjection_zero u).trans hu
  have hcut : inner ℂ v (T u)-finiteReferenceDiagonalPairing N T v u =
      inner ℂ (C v) (T (C u))-finiteReferenceDiagonalPairing N T (C v) (C u) := by
    rw [inner_sub_finiteReferenceDiagonalPairing_eq_off N T v u hv₀ hu₀,
      inner_sub_finiteReferenceDiagonalPairing_eq_off N T (C v) (C u)
        (axialProjection_zero_axialBandGraphProjection _ v hv₀)
        (axialProjection_zero_axialBandGraphProjection _ u hu₀)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp only [hij,ite_true]
    · rw [ite_eq_right hij,ite_eq_right hij]
      exact stationaryField_finiteReference_cross_eq_of_trace α hα G hG b c hA hB E s hdegree N
        (fun h => hij (Subtype.ext h)) v u
  have hfull : inner ℂ (C v) (T (C u)) = ∑ m ∈ R, ∑ r ∈ R, F m r := by
    change inner ℂ (axialBandGraphProjection (N+M) v) (T (axialBandGraphProjection (N+M) u)) = _
    rw [← sum_finiteReferenceTraceRows_projection _ v hv,← sum_finiteReferenceTraceRows_projection _ u hu,
      map_sum,inner_sum]
    exact Finset.sum_congr rfl fun _ _ => sum_inner _ _ _
  have hdiag := finiteReferenceDiagonalPairing_band_eq N (N+M) T v u hv hu
  have hfar (m r : ℤ) (h : (M : ℤ) < |r-m|) : F m r = 0 :=
    stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdegree
      (axialProjection_supported r v) (axialProjection_supported m u)
      (fun i hi j hj => (show i = r from hi) ▸ (show j = m from hj) ▸ h)
  have hbridge : inner ℂ (V v) (finiteAxialBridge α hα s D (V u)) =
      ∑ m ∈ R, ∑ r ∈ R,
        (F m r - if finiteReferenceLabel N m = finiteReferenceLabel N r then F m r else 0) := by
    unfold finiteAxialBridge
    simp only [sum_apply,inner_sum]
    change (∑ e ∈ D, inner ℂ (V v) (finiteAxialHop α hα s e.2 e.1 (V u))) = _
    calc
      _ = ∑ e ∈ D, F e.1 e.2 := by
        apply Finset.sum_congr rfl
        intro e he
        exact (stationaryField_linkedPencil_pair_eq_finiteAxialHop α hα G hG b c hA hB E s
          (finiteReferenceEdge_ne he) v u).symm
      _ = ∑ m ∈ R, ∑ r ∈ R,
          if finiteReferenceLabel N m ≠ finiteReferenceLabel N r ∧ |r-m| ≤ (M : ℤ) then F m r else 0 := by
        rw [show D = (R ×ˢ R).filter _ from rfl,Finset.sum_filter,Finset.sum_product]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro r _
        by_cases heq : finiteReferenceLabel N m = finiteReferenceLabel N r
        · simp [heq]
        · by_cases hd : |r-m| ≤ (M : ℤ)
          · simp [heq,hd]
          · simp [heq,hd,hfar m r (lt_of_not_ge hd)]
  have hdiff : inner ℂ (C v) (T (C u))-finiteReferenceDiagonalPairing N T (C v) (C u) =
      inner ℂ (V v) (finiteAxialBridge α hα s D (V u)) := by
    rw [show C v = axialBandGraphProjection (N+M) v from rfl,show C u = axialBandGraphProjection (N+M) u from rfl,
      hdiag,← show C v = axialBandGraphProjection (N+M) v from rfl,
      ← show C u = axialBandGraphProjection (N+M) u from rfl,hfull,hbridge]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_sub_distrib]
  have hfinal := hcut.trans hdiff
  linear_combination -hfinal

end PeriodicAcoustic.Class38
