import PeriodicAcoustic.Class38FiniteReferencePartition
import PeriodicAcoustic.Class38FiniteHopOperator

/-! Only finitely many nonzero axial rows can participate in the
off-diagonal part of the finite-degree reference. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The nonzero axial trace rows between `-J` and `J`. -/
def finiteReferenceTraceRows (J : ℕ) : Finset ℤ := (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0

theorem mem_finiteReferenceTraceRows {J : ℕ} {r : ℤ} :
    r ∈ finiteReferenceTraceRows J ↔ r ≠ 0 ∧ |r| ≤ (J : ℤ) := by
  simp only [finiteReferenceTraceRows,Finset.mem_erase,Finset.mem_Icc,abs_le]

/-- Omitted hops are ordered pairs of nonzero trace labels, whose blocks
are distinct and whose displacement belongs to the possible axial support. -/
def finiteReferenceEdges (N M : ℕ) : Finset (ℤ × ℤ) :=
  let rows := finiteReferenceTraceRows (N+M)
  (rows ×ˢ rows).filter fun e => finiteReferenceLabel N e.1 ≠ finiteReferenceLabel N e.2 ∧ |e.2-e.1| ≤ (M : ℤ)

theorem mem_finiteReferenceEdges {N M : ℕ} {e : ℤ × ℤ} :
    e ∈ finiteReferenceEdges N M ↔
      (e.1 ∈ finiteReferenceTraceRows (N+M) ∧ e.2 ∈ finiteReferenceTraceRows (N+M)) ∧
      finiteReferenceLabel N e.1 ≠ finiteReferenceLabel N e.2 ∧ |e.2-e.1| ≤ (M : ℤ) := by
  simp only [finiteReferenceEdges,Finset.mem_filter,Finset.mem_product]

theorem finiteReferenceEdge_ne {N M : ℕ} {e : ℤ × ℤ} (he : e ∈ finiteReferenceEdges N M) : e.2 ≠ e.1 :=
  fun h => (mem_finiteReferenceEdges.mp he).2.1 (congrArg (finiteReferenceLabel N) h.symm)

/-- Any Fourier label outside the retained rows is farther than the
allowed hopping range from every label in a different block. -/
theorem finiteReferenceLabel_separated_of_far {N M : ℕ} {r m : ℤ}
    (hr : ((N+M : ℕ) : ℤ) < |r|) (hrm : finiteReferenceLabel N r ≠ finiteReferenceLabel N m) :
    (M : ℤ) < |r-m| := by
  rw [Nat.cast_add] at hr
  rcases le_or_gt 0 r with h | h
  · rw [abs_of_nonneg h] at hr
    have hpos : (N : ℤ) < r := by omega
    have hm : m ≤ (N : ℤ) := by
      by_contra! hm
      exact hrm (((finiteReferenceLabel_eq_posTail_iff N r).mpr hpos).trans
        ((finiteReferenceLabel_eq_posTail_iff N m).mpr hm).symm)
    exact (show (M : ℤ) < r-m by omega).trans_le (le_abs_self _)
  · rw [abs_of_neg h] at hr
    have hneg : r < -(N : ℤ) := by omega
    have hm : -(N : ℤ) ≤ m := by
      by_contra! hm
      exact hrm (((finiteReferenceLabel_eq_negTail_iff N r).mpr hneg).trans
        ((finiteReferenceLabel_eq_negTail_iff N m).mpr hm).symm)
    exact (show (M : ℤ) < -(r-m) by omega).trans_le (neg_le_abs _)

theorem axialProjection_zero_eq_axialBandGraphProjection_zero (u : formGraph 0) :
    axialProjection 0 u = axialBandGraphProjection 0 u := by
  simp [axialBandGraphProjection]

theorem sum_finiteReferenceTraceRows_projection (J : ℕ) (u : formGraph 0)
    (hu : axialBandGraphProjection 0 u = 0) :
    (∑ r ∈ finiteReferenceTraceRows J, axialProjection r u) = axialBandGraphProjection J u := by
  have hu₀ : axialProjection 0 u = 0 := (axialProjection_zero_eq_axialBandGraphProjection_zero u).trans hu
  have hz : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := Finset.mem_Icc.mpr (by omega)
  unfold finiteReferenceTraceRows axialBandGraphProjection
  rw [sum_apply]
  have he := Finset.sum_erase_add (Finset.Icc (-(J : ℤ)) (J : ℤ)) (fun r => axialProjection r u) hz
  rwa [hu₀,add_zero] at he

theorem axialProjection_zero_axialBandGraphProjection (J : ℕ) (u : formGraph 0)
    (hu : axialProjection 0 u = 0) : axialProjection 0 (axialBandGraphProjection J u) = 0 := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  have h := congrArg (fun v => mFourierCoeff (formGraphValue 0 v) n) hu
  rw [axialProjection_value_coeff] at h
  rw [axialProjection_value_coeff,axialBandGraphProjection_value_coeff]
  by_cases hn : n 0 = 0
  · simpa only [hn,abs_zero,Int.natCast_nonneg,ite_true] using h
  · simpa only [hn,ite_false] using h

private theorem finiteReferenceGraphProjection_support (N : ℕ) (i : ℤ) (v : formGraph 0) :
    AxialL2SupportedOn {r | finiteReferenceLabel N r = i}
      (formGraphValue 0 (finiteReferenceGraphProjection N i v)) := by
  intro n hn
  rw [finiteReferenceGraphProjection_coeff,ite_eq_right (show finiteReferenceLabel N (n 0) ≠ i from hn)]

private theorem finiteReferenceGraphProjection_far_support (N M : ℕ) (i : ℤ) (v : formGraph 0) :
    AxialL2SupportedOn {r | finiteReferenceLabel N r = i ∧ ((N+M : ℕ) : ℤ) < |r|}
      (formGraphValue 0 (finiteReferenceGraphProjection N i (v-axialBandGraphProjection (N+M) v))) := by
  intro n hn
  rw [finiteReferenceGraphProjection_coeff,← coefficientCLM_apply n,map_sub,map_sub,
    coefficientCLM_apply,coefficientCLM_apply,axialBandGraphProjection_value_coeff]
  by_cases h : finiteReferenceLabel N (n 0) = i
  · have hp : |n 0| ≤ ((N+M : ℕ) : ℤ) := not_lt.mp fun hp => hn ⟨h,hp⟩
    simp only [h,hp,ite_true,sub_self]
  · rw [ite_eq_right h]

/-- Between distinct reference blocks the entire weak pairing is supported
on the finite trace, even when one of the blocks is an infinite tail. -/
theorem stationaryField_finiteReference_cross_eq_of_trace
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) (s : ℂ) {M : ℕ} (hdegree : AxialProfileDegree M α) (N : ℕ)
    {i j : ℤ} (hij : i ≠ j) (v u : formGraph 0) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
    let C := axialBandGraphProjection (N+M)
    inner ℂ (finiteReferenceGraphProjection N i v) (T (finiteReferenceGraphProjection N j u)) =
      inner ℂ (finiteReferenceGraphProjection N i (C v)) (T (finiteReferenceGraphProjection N j (C u))) := by
  dsimp only
  let T := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
  let C := axialBandGraphProjection (N+M)
  let P := finiteReferenceGraphProjection N i
  let Q := finiteReferenceGraphProjection N j
  have hin (r m : ℤ) (hr : finiteReferenceLabel N r = i) (hm : finiteReferenceLabel N m = j) :
      finiteReferenceLabel N r ≠ finiteReferenceLabel N m := by rw [hr,hm]; exact hij
  have hleft : inner ℂ (P (v-C v)) (T (Q u)) = 0 :=
    stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdegree
      (finiteReferenceGraphProjection_far_support N M i v) (finiteReferenceGraphProjection_support N j u)
      (fun r hr m hm => finiteReferenceLabel_separated_of_far hr.2 (hin r m hr.1 hm))
  have hright : inner ℂ (P (C v)) (T (Q (u-C u))) = 0 :=
    stationaryField_linkedPencil_eq_zero_of_separated_axialSupport α hα G hG b c hA hB E s hdegree
      (finiteReferenceGraphProjection_support N i (C v)) (finiteReferenceGraphProjection_far_support N M j u)
      (fun r hr m hm => by rw [abs_sub_comm]; exact finiteReferenceLabel_separated_of_far hm.2 (hin r m hr hm.1).symm)
  rw [map_sub,inner_sub_left] at hleft
  rw [map_sub,map_sub,inner_sub_right] at hright
  exact (sub_eq_zero.mp hleft).trans (sub_eq_zero.mp hright)

end PeriodicAcoustic.Class38
