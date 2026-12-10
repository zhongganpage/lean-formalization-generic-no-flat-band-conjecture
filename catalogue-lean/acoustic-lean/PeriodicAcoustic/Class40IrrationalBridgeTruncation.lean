import PeriodicAcoustic.Class40IrrationalWeakCrossing
import PeriodicAcoustic.Class39UniformTruncation

/-! The off-diagonal omitted bridge has a summable axial-lag envelope
and finite truncations compatible with the actual shifted shell masks. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Trace edges are ordered as source and target, and never include a
diagonal already carried by the full reference. -/
def distinctOmittedTraceEdges (N : ℕ) (J : Finset ℤ) : Finset (ℤ × ℤ) :=
  (J ×ˢ J).filter fun e => IsOmittedAxialPair N e.2 e.1 ∧ e.2 ≠ e.1

theorem mem_distinctOmittedTraceEdges {N : ℕ} {J : Finset ℤ} {e : ℤ × ℤ} :
    e ∈ distinctOmittedTraceEdges N J ↔
      (e.1 ∈ J ∧ e.2 ∈ J) ∧ (IsOmittedAxialPair N e.2 e.1 ∧ e.2 ≠ e.1) := by
  rw [distinctOmittedTraceEdges,Finset.mem_filter,Finset.mem_product]

theorem distinctOmittedTraceEdges_nonDiagonal {N : ℕ} {J : Finset ℤ} {e : ℤ × ℤ}
    (he : e ∈ distinctOmittedTraceEdges N J) : e.1 ≠ e.2 :=
  (mem_distinctOmittedTraceEdges.mp he).2.2.symm

/-- The ordinary finite trace compression of the omitted operator is
exactly the finite ordered bridge to which shell clearing applies. -/
theorem finiteOmittedAxialMatrix_distinct_eq_bridge
    (N : ℕ) (J : Finset ℤ) (z : ℂ) (α : Cell → ℝ) (hα : Continuous α) :
    finiteOmittedAxialMatrix N J (distinctAxialHopBlocks z (axialProfileMultiplier α hα)) =
      finiteAxialBridge α hα z (distinctOmittedTraceEdges N J) := by
  unfold finiteOmittedAxialMatrix finiteAxialBridge distinctOmittedTraceEdges
  rw [Finset.sum_filter,Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : IsOmittedAxialPair N r m
  · rw [ite_eq_left h]
    by_cases hrm : r = m
    · simp only [hrm,ne_eq,not_true_eq_false,and_false,ite_false,distinctAxialHopBlocks,ite_true,
        projectedAxialBlock,ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp]
    · rw [ite_eq_left (And.intro h hrm)]
      ext1 f
      simp only [projectedAxialBlock,distinctAxialHopBlocks,ite_eq_right hrm,ContinuousLinearMap.comp_apply,
        finiteAxialHop,smul_apply,map_smul]
  · rw [ite_eq_right h,ite_eq_right (fun hp => h hp.1)]

/-- The distinct-pair mask preserves the same bound on every retained
axial lag as for the unmasked principal coefficient. -/
theorem distinctAxialHopBlocks_lag_norm_le
    (N : ℕ) (z : ℂ) (A : CellL2 →L[ℂ] CellL2)
    (eA : ℤ → ℝ) (heA : ∀ j, 0 ≤ eA j)
    (hA : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (A u)‖ ≤ eA (r-m)*‖v‖*‖u‖)
    (j r : ℤ) (hr : r ∈ omittedAxialLagRows N j) :
    ‖projectedAxialBlock (distinctAxialHopBlocks z A) r (r-j)‖ ≤
      class39OmittedLagBudget N z eA (fun _ => 0) j := by
  by_cases hj : r = r-j
  · simp only [projectedAxialBlock,distinctAxialHopBlocks,ite_eq_left hj,
      ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,norm_zero]
    exact class39OmittedLagBudget_nonneg N z eA (fun _ => 0) heA (fun _ => le_rfl) j
  · have hBlock : distinctAxialHopBlocks z A r (r-j) = class39OmittedBlocks z A 0 r (r-j) := by
      simp only [distinctAxialHopBlocks,ite_eq_right hj,class39OmittedBlocks,add_zero]
      rfl
    unfold projectedAxialBlock
    rw [hBlock]
    exact class39OmittedBlock_norm_le N z A 0 eA (fun _ => 0) heA (fun _ => le_rfl) hA
      (fun _ _ _ _ _ _ => by simp) j r hr

/-- Uniform fourth axial derivative data suffice for the omitted bridge
and exact graph identity. No transverse derivative bound is needed. -/
theorem distinctAxialHopBlocks_lag_data
    (N : ℕ) (z : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) {A₀ A₄ : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄)
    (h0 : ∀ x, |α x| ≤ A₀)
    (h4 : ∀ x, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄) :
    let W := distinctAxialHopBlocks z (axialProfileMultiplier α hα)
    let e := class39OmittedLagBudget N z (axialDerivativeEnvelope A₀ A₄) (fun _ => 0)
    (∀ j, 0 ≤ e j) ∧ Summable e ∧
      (∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) ∧
      Summable (omittedAxialLag N W) := by
  dsimp only
  let d := axialDerivativeEnvelope A₀ A₄
  let e := class39OmittedLagBudget N z d (fun _ => 0)
  let W := distinctAxialHopBlocks z (axialProfileMultiplier α hα)
  have hd := axialDerivativeEnvelope_nonneg hA₀ hA₄
  have he := class39OmittedLagBudget_nonneg N z d (fun _ => 0) hd (fun _ => le_rfl)
  have hES (p : ℕ) (hp : p ≤ 2) := summable_axialDerivativeEnvelope_moment hA₀ hA₄ hp
  have heS : Summable e := class39OmittedLagBudget_summable N z d (fun _ => 0)
    (by simpa only [pow_zero,one_mul] using hES 0 (by decide))
    (by simpa only [pow_one] using hES 1 (by decide)) (hES 2 le_rfl) summable_zero
  have hA (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v)
      (hu : AxialL2SupportedOn {m} u) :
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ d (r-m)*‖v‖*‖u‖ :=
    axialProfileMultiplier_inner_le_axialDerivativeEnvelope α hα hs h0 h4 r m hv hu
  have hW := distinctAxialHopBlocks_lag_norm_le N z (axialProfileMultiplier α hα) d hd hA
  exact ⟨he,heS,hW,(Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => omittedAxialLag_opNorm_le N W j (he j) (hW j)) heS).of_norm⟩

/-- The finite ordered bridge is supported on its trace on both sides
and bounded by the common omitted-lag envelope. -/
theorem finiteDistinctAxialBridge_bound_supported
    (N : ℕ) (J : Finset ℤ) (z : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j →
      ‖projectedAxialBlock (distinctAxialHopBlocks z (axialProfileMultiplier α hα)) r (r-j)‖ ≤ e j) :
    let K := finiteAxialBridge α hα z (distinctOmittedTraceEdges N J)
    let P := finiteAxialTrace J
    ‖K‖ ≤ ∑' j, e j ∧ P.comp (K.comp P) = K := by
  simpa only [finiteOmittedAxialMatrix_distinct_eq_bridge] using
    finiteOmittedAxialMatrix_bound_supported N J _ e he hs hW

/-- One trace cutoff suffices for every smooth axial profile in the
given derivative budget. The exact finite operator is the ordered bridge. -/
theorem exists_uniform_distinctAxialBridge_tail_lt
    (N : ℕ) (z : ℂ) {A₀ A₄ δ : ℝ} (hA₀ : 0 ≤ A₀) (hA₄ : 0 ≤ A₄) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ (α : Cell → ℝ) (hα : Continuous α),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, |α x| ≤ A₀) →
      (∀ x, ‖((scalarMomentum 0)^[4] (fun y => (α y : ℂ))) x‖ ≤ A₄) →
      let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
      let W := distinctAxialHopBlocks z (axialProfileMultiplier α hα)
      ‖omittedAxialOperator N W-finiteAxialBridge α hα z (distinctOmittedTraceEdges N J)‖ < δ := by
  let d := axialDerivativeEnvelope A₀ A₄
  let e := class39OmittedLagBudget N z d (fun _ => 0)
  have hES (p : ℕ) (hp : p ≤ 2) := summable_axialDerivativeEnvelope_moment hA₀ hA₄ hp
  have heS : Summable e := class39OmittedLagBudget_summable N z d (fun _ => 0)
    (by simpa only [pow_zero,one_mul] using hES 0 (by decide))
    (by simpa only [pow_one] using hES 1 (by decide)) (hES 2 le_rfl) summable_zero
  have he := class39OmittedLagBudget_nonneg N z d (fun _ => 0)
    (axialDerivativeEnvelope_nonneg hA₀ hA₄) (fun _ => le_rfl)
  obtain ⟨M,hM⟩ := exists_uniform_finiteOmittedAxialMatrix_tail_lt N e he heS hδ
  refine ⟨M,fun α hα hs h0 h4 => ?_⟩
  have hW := (distinctAxialHopBlocks_lag_data N z α hα hs hA₀ hA₄ h0 h4).2.2.1
  simpa only [finiteOmittedAxialMatrix_distinct_eq_bridge] using hM _ hW

end PeriodicAcoustic.Class40
