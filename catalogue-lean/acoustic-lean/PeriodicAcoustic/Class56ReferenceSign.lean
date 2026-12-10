import PeriodicAcoustic.Class56ReferenceCrossing
import PeriodicAcoustic.Class39HalfShiftSign

/-! The exact sign operator on the four physical reference blocks. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class39

attribute [local instance] circleHaarMeasureSpace

theorem sourceReferenceProjection_coeff (j : Fin 4) (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (sourceReferenceProjection j u)) n =
      if sourceReferenceGroup (n 0) = j then mFourierCoeff (formGraphValue 0 u) n else 0 := by
  have h0 : finiteReferenceLabel 1 (n 0) = -2 ↔ (n 0) ≤ -2 := by unfold finiteReferenceLabel; omega
  have h1 : finiteReferenceLabel 1 (n 0) = -1 ↔ (n 0) = -1 := by unfold finiteReferenceLabel; omega
  have h2 : finiteReferenceLabel 1 (n 0) = 0 ↔ (n 0) = 0 := by unfold finiteReferenceLabel; omega
  have h3 : finiteReferenceLabel 1 (n 0) = 1 ↔ (n 0) = 1 := by unfold finiteReferenceLabel; omega
  have h4 : finiteReferenceLabel 1 (n 0) = 2 ↔ 2 ≤ (n 0) := by unfold finiteReferenceLabel; omega
  have hg0 : sourceReferenceGroup (n 0) = 0 ↔ (n 0) ≤ -2 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg1 : sourceReferenceGroup (n 0) = 1 ↔ (n 0) = -1 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg2 : sourceReferenceGroup (n 0) = 2 ↔ (n 0) = 0 := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all
  have hg3 : sourceReferenceGroup (n 0) = 3 ↔ 1 ≤ (n 0) := by
    unfold sourceReferenceGroup
    split_ifs <;> simp_all <;> omega
  fin_cases j
  · change mFourierCoeff (formGraphValue 0 (finiteReferenceGraphProjection 1 (-2) u)) n = _
    change _ = (if sourceReferenceGroup (n 0) = (0:Fin 4) then _ else _)
    simp only [finiteReferenceGraphProjection_coeff,h0,hg0]
  · change mFourierCoeff (formGraphValue 0 (finiteReferenceGraphProjection 1 (-1) u)) n = _
    change _ = (if sourceReferenceGroup (n 0) = (1:Fin 4) then _ else _)
    simp only [finiteReferenceGraphProjection_coeff,h1,hg1]
  · change mFourierCoeff (formGraphValue 0 (finiteReferenceGraphProjection 1 0 u)) n = _
    change _ = (if sourceReferenceGroup (n 0) = (2:Fin 4) then _ else _)
    simp only [finiteReferenceGraphProjection_coeff,h2,hg2]
  · change mFourierCoeff (formGraphValue 0
      ((finiteReferenceGraphProjection 1 1+finiteReferenceGraphProjection 1 2) u)) n =
        (if sourceReferenceGroup (n 0) = (3:Fin 4) then _ else _)
    simp only [add_apply,map_add,← coefficientCLM_apply n]
    simp only [coefficientCLM_apply,finiteReferenceGraphProjection_coeff,h3,h4,hg3]
    by_cases hA : (n 0)=1
    · rw [ite_eq_left hA,ite_eq_right (show ¬ 2 ≤ (n 0) by omega),add_zero,
        ite_eq_left (show 1 ≤ (n 0) by omega)]
    · by_cases hB : 2 ≤ (n 0)
      · rw [ite_eq_right hA,ite_eq_left hB,zero_add,ite_eq_left (show 1 ≤ (n 0) by omega)]
      · rw [ite_eq_right hA,ite_eq_right hB,add_zero,ite_eq_right (show ¬ 1 ≤ (n 0) by omega)]

theorem sourceReferenceProjection_axialRow (j : Fin 4) (r : ℤ) (u : formGraph 0) :
    axialProjection r (sourceReferenceProjection j u) =
      if sourceReferenceGroup r = j then axialProjection r u else 0 := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  have hzero : mFourierCoeff (0:CellL2) n = 0 := by rw [← coefficientCLM_apply n,map_zero]
  by_cases hn : n 0 = r <;> by_cases hj : sourceReferenceGroup r = j <;>
    simp [hn,hj,sourceReferenceProjection_coeff,axialProjection_value_coeff]
  all_goals exact hzero.symm

theorem sourceReferenceProjection_negative_support (u : formGraph 0) :
    AxialL2SupportedOn (Iic (-2:ℤ)) (formGraphValue 0 (sourceReferenceProjection 0 u)) := by
  intro n hn
  rw [sourceReferenceProjection_coeff,ite_eq_right]
  have h : ¬ n 0 ≤ -2 := hn
  simp [sourceReferenceGroup,h]
  split_ifs <;> decide

theorem sourceReferenceProjection_positive_support (u : formGraph 0) :
    AxialL2SupportedOn (Ioi (0:ℤ)) (formGraphValue 0 (sourceReferenceProjection 3 u)) := by
  intro n hn
  rw [sourceReferenceProjection_coeff,ite_eq_right]
  have h : n 0 ≤ 0 := le_of_not_gt hn
  have hc : n 0 ≤ -2 ∨ n 0 = -1 ∨ n 0 = 0 := by omega
  rcases hc with ha | ha | ha <;> simp [sourceReferenceGroup,ha]

theorem sourceReferenceProjection_center_neg (u : formGraph 0) :
    sourceReferenceProjection 1 u = axialProjection (-1) u :=
  finiteReferenceGraphProjection_central (by decide : -(1:ℤ) ≤ -1 ∧ (-1:ℤ) ≤ 1) u

theorem sourceReferenceProjection_center_zero (u : formGraph 0) :
    sourceReferenceProjection 2 u = axialProjection 0 u :=
  finiteReferenceGraphProjection_central (by decide : -(1:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 1) u

theorem sum_sourceReferenceProjection (u : formGraph 0) :
    ∑ j : Fin 4, sourceReferenceProjection j u = u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  simp only [← coefficientCLM_apply n,map_sum]
  simp only [coefficientCLM_apply,sourceReferenceProjection_coeff]
  rw [Finset.sum_eq_single (sourceReferenceGroup (n 0))]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj)]
  · simp

/-- The axial half-shift sign on the physical weak graph. -/
def sourceReferenceSign : formGraph 0 →L[ℂ] formGraph 0 :=
  -sourceReferenceProjection 0-sourceReferenceProjection 1+
    sourceReferenceProjection 2+sourceReferenceProjection 3

private theorem sourceReferenceGroup_neg (r : ℤ) (hr : r < 0) :
    sourceReferenceGroup r = 0 ∨ sourceReferenceGroup r = 1 := by
  have h : r ≤ -2 ∨ r = -1 := by omega
  rcases h with h | h <;> simp [sourceReferenceGroup,h]

private theorem sourceReferenceGroup_nonneg (r : ℤ) (hr : 0 ≤ r) :
    sourceReferenceGroup r = 2 ∨ sourceReferenceGroup r = 3 := by
  have h0 : ¬ r ≤ -2 := by omega
  have h1 : r ≠ -1 := by omega
  by_cases h : r = 0 <;> simp [sourceReferenceGroup,h0,h1,h]

theorem sourceReferenceSign_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (sourceReferenceSign u)) n =
      if n 0 < 0 then -mFourierCoeff (formGraphValue 0 u) n else mFourierCoeff (formGraphValue 0 u) n := by
  simp only [sourceReferenceSign,neg_apply,sub_apply,add_apply,map_neg,map_sub,map_add,
    ← coefficientCLM_apply n]
  simp only [coefficientCLM_apply,sourceReferenceProjection_coeff]
  by_cases hn : n 0 < 0
  · rcases sourceReferenceGroup_neg _ hn with hj | hj <;> simp [hn,hj]
  · rcases sourceReferenceGroup_nonneg _ (le_of_not_gt hn) with hj | hj <;> simp [hn,hj]

theorem sourceReferenceProjection_sign (j : Fin 4) (u : formGraph 0) :
    sourceReferenceProjection j (sourceReferenceSign u) =
      if j < 2 then -sourceReferenceProjection j u else sourceReferenceProjection j u := by
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [sourceReferenceProjection_coeff,sourceReferenceSign_coeff]
  have hs (h : sourceReferenceGroup (n 0) = j) : (n 0 < 0) ↔ (j < 2) := by
    rw [← h]
    constructor
    · intro hn
      rcases sourceReferenceGroup_neg _ hn with h₀ | h₁
      · rw [h₀]; decide
      · rw [h₁]; decide
    · intro hn
      by_contra! hh
      rcases sourceReferenceGroup_nonneg _ hh with h₂ | h₃
      · rw [h₂] at hn
        exact (by decide : ¬ ((2:Fin 4)<2)) hn
      · rw [h₃] at hn
        exact (by decide : ¬ ((3:Fin 4)<2)) hn
  by_cases h : sourceReferenceGroup (n 0) = j
  · by_cases hj : j < 2
    · rw [ite_eq_left h,ite_eq_left ((hs h).mpr hj),ite_eq_left hj,map_neg]
      simp only [← coefficientCLM_apply n,map_neg]
      simp only [coefficientCLM_apply,sourceReferenceProjection_coeff,ite_eq_left h]
    · rw [ite_eq_left h,ite_eq_right (fun hn => hj ((hs h).mp hn)),ite_eq_right hj,
        sourceReferenceProjection_coeff,ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases hj : j < 2
    · rw [ite_eq_left hj,map_neg,← coefficientCLM_apply n,map_neg,coefficientCLM_apply,
        sourceReferenceProjection_coeff,ite_eq_right h,neg_zero]
    · rw [ite_eq_right hj,sourceReferenceProjection_coeff,ite_eq_right h]

/-- The exact sign on any single value row. -/
theorem sourceReferenceSign_value_projection (r : ℤ) (u : formGraph 0) :
    axialL2Projection r (formGraphValue 0 (sourceReferenceSign u)) =
      (halfShiftSign r:ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  have hCoeff (c : ℂ) (f : CellL2) : mFourierCoeff (c • f : CellL2) n = c*mFourierCoeff f n := by
    rw [← coefficientCLM_apply n,map_smul,smul_eq_mul,coefficientCLM_apply]
  simp only [mFourierBasis_repr,hCoeff,axialL2Projection_coeff,sourceReferenceSign_coeff]
  by_cases hn : n 0 = r
  · simp only [hn,ite_true]
    by_cases hr : 0 ≤ r
    · simp [hr,not_lt.mpr hr,halfShiftSign]
    · simp [hr,lt_of_not_ge hr,halfShiftSign]
  · simp [hn]

private theorem sum_fin_four (f : Fin 4 → ℂ) :
    (∑ j, f j) = f 0+f 1+f 2+f 3 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,
    Fin.sum_univ_zero,add_zero]
  change f 0+(f 1+(f 2+f 3)) = _
  abel

theorem sourceReferenceCompression_signed_inner (T : formGraph 0 →L[ℂ] formGraph 0)
    (u : formGraph 0) :
    let x (j : Fin 4) := sourceReferenceProjection j u
    inner ℂ (sourceReferenceSign u) (sourceReferenceCompression T u) =
      -inner ℂ (x 0) (T (x 0))-inner ℂ (x 1) (T (x 1))+
        inner ℂ (x 2) (T (x 2))+inner ℂ (x 3) (T (x 3)) := by
  let x (j : Fin 4) := sourceReferenceProjection j u
  change _ = -inner ℂ (x 0) (T (x 0))-inner ℂ (x 1) (T (x 1))+
    inner ℂ (x 2) (T (x 2))+inner ℂ (x 3) (T (x 3))
  simp only [sourceReferenceCompression,sum_apply,inner_sum,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,sourceReferenceProjection_sign]
  change (∑ j, inner ℂ (if j < 2 then -x j else x j) (T (x j))) = _
  rw [sum_fin_four]
  have h0 : (0:Fin 4)<2 := by decide
  have h1 : (1:Fin 4)<2 := by decide
  have h2 : ¬ (2:Fin 4)<2 := by decide
  have h3 : ¬ (3:Fin 4)<2 := by decide
  simp only [h0,h1,h2,h3,ite_true,ite_false,inner_neg_left,sub_eq_add_neg]

theorem sourceReferenceSign_involutive : Function.Involutive sourceReferenceSign := by
  intro u
  apply finiteReferenceGraph_eq_of_coeff
  intro n
  rw [sourceReferenceSign_coeff,sourceReferenceSign_coeff]
  by_cases h : n 0 < 0 <;> simp [h]

theorem sourceReferenceSign_projection_norm (r : ℤ) (u : formGraph 0) :
    ‖axialL2Projection r (formGraphValue 0 (sourceReferenceSign u))‖ =
      ‖axialL2Projection r (formGraphValue 0 u)‖ := by
  rw [sourceReferenceSign_value_projection,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_halfShiftSign,one_mul]

/-- Conjugation and the involutive row sign transfer every signed form
bound to the adjoint. -/
theorem sourceReferenceSign_adjoint_im (D : formGraph 0 →L[ℂ] formGraph 0) (u : formGraph 0) :
    (inner ℂ (-sourceReferenceSign u) (D.adjoint u)).im =
      (inner ℂ (sourceReferenceSign (sourceReferenceSign u)) (D (sourceReferenceSign u))).im := by
  rw [sourceReferenceSign_involutive u,inner_neg_left,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm u (D (sourceReferenceSign u)),Complex.neg_im,Complex.conj_im]

end PeriodicAcoustic.Class56
