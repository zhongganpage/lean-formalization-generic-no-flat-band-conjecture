import PeriodicAcoustic.Class56PhysicalReferenceEquation
import PeriodicAcoustic.Class56ExplicitCutoffCriterion

/-! The normalized physical reference satisfies the precise shell
tails and gives the literal Class 56 high-energy exclusion. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate Classical

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private def sourceShellSet (e : ℝ) (β : TransversePhase) : Set Index :=
  constantFiniteHopShell 1 (physicalScale*e) (physicalScale*shellHalfWidth)
    (fun j => 2*Real.pi*β j) 0 crossingReferenceRows

def sourceShellProjection (e : ℝ) (β : TransversePhase) : CellL2 →L[ℂ] CellL2 :=
  constantFiniteHopShellProjection 1 (physicalScale*e) (physicalScale*shellHalfWidth)
    (fun j => 2*Real.pi*β j) 0 crossingReferenceRows

private theorem sourceShellSet_mem_iff (e : ℝ) (β : TransversePhase) (n : Index) :
    n ∈ sourceShellSet e β ↔ n 0 ∈ crossingReferenceRows ∧
      |freeTransverseEnergy 1 1 β (fun i => n i.succ)-e| ≤ shellHalfWidth := by
  have hPhase : shiftedTransversePhase (fun j => 2*Real.pi*β j) 0 (n 0) =
      fun j => 2*Real.pi*β j := by
    funext j
    simp [shiftedTransversePhase]
  change (n 0 ∈ crossingReferenceRows ∧
      |freeTransverseEnergy 1 (2*Real.pi) (shiftedTransversePhase (fun j => 2*Real.pi*β j) 0 (n 0))
        (fun i => n i.succ)-physicalScale*e| ≤ physicalScale*shellHalfWidth) ↔ _
  rw [hPhase,freeTransverseEnergy_physical_scale,← mul_sub,abs_mul,abs_of_pos physicalScale_pos]
  constructor
  · rintro ⟨hn,hgap⟩
    exact ⟨hn,le_of_mul_le_mul_left hgap physicalScale_pos⟩
  · rintro ⟨hn,hgap⟩
    exact ⟨hn,mul_le_mul_of_nonneg_left hgap physicalScale_pos.le⟩

private theorem sourceShellProjection_coeff (e : ℝ) (β : TransversePhase) (f : CellL2) (n : Index) :
    mFourierCoeff (sourceShellProjection e β f) n =
      if n ∈ sourceShellSet e β then mFourierCoeff f n else 0 :=
  constantFiniteHopShellProjection_coeff _ _ _ _ _ _ _ _

private theorem exactTraceShell_tail (e : ℝ) (β : TransversePhase)
    (R B : CellL2 →L[ℂ] CellL2) (hB : ‖B‖ ≤ 30)
    (hY : ‖(finiteAxialTrace tenReferenceRows).comp (R.comp (finiteAxialTrace crossingReferenceRows))‖ ≤ 10)
    (hRow : ∀ f : CellL2, ∀ n : Index, n 0 ∈ crossingReferenceRows →
      ((freeTransverseEnergy 1 1 β (fun i => n i.succ)-e:ℝ):ℂ)*
          mFourierCoeff (finiteAxialTrace crossingReferenceRows (R (finiteAxialTrace crossingReferenceRows f))) n =
        mFourierCoeff (finiteAxialTrace crossingReferenceRows f-
          B (finiteAxialTrace tenReferenceRows (R (finiteAxialTrace crossingReferenceRows f)))) n) :
    ‖(1-sourceShellProjection e β).comp
        ((finiteAxialTrace crossingReferenceRows).comp (R.comp (finiteAxialTrace crossingReferenceRows)))‖ ≤
      301/shellHalfWidth := by
  let P := finiteAxialTrace crossingReferenceRows
  let Y := (finiteAxialTrace tenReferenceRows).comp (R.comp P)
  let C := P.comp (R.comp P)
  let X := (1-sourceShellProjection e β).comp C
  have hL : 0 < shellHalfWidth := by norm_num [shellHalfWidth]
  apply ContinuousLinearMap.opNorm_le_bound X (by positivity)
  intro f
  let x := X f
  let y := P f-B (Y f)
  have hx (n : Index) : mFourierCoeff x n =
      if n ∈ sourceShellSet e β then 0 else mFourierCoeff (C f) n := by
    change mFourierCoeff (C f-sourceShellProjection e β (C f)) n = _
    simp only [← coefficientCLM_apply n,map_sub]
    simp only [coefficientCLM_apply,sourceShellProjection_coeff]
    split_ifs <;> simp
  have hc0 (n : Index) (hn : n 0 ∉ crossingReferenceRows) :
      mFourierCoeff (C f) n = 0 := by
    change mFourierCoeff (finiteAxialTrace crossingReferenceRows (R (P f))) n = 0
    rw [finiteAxialTrace_coeff,ite_eq_right hn]
  let b := mFourierBasis (d := Fin 3)
  have hD : ‖(shellHalfWidth:ℂ) • b.repr x‖ ≤ ‖b.repr y‖ := by
    apply lp.norm_mono (by norm_num)
    intro n
    change ‖(((shellHalfWidth:ℂ) • b.repr x) n : ℂ)‖ ≤ ‖(b.repr y n : ℂ)‖
    simp only [lp.coeFn_smul,Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hL,b,mFourierBasis_repr,hx]
    by_cases hs : n ∈ sourceShellSet e β
    · simp [hs]
    · rw [ite_eq_right hs]
      by_cases hn : n 0 ∈ crossingReferenceRows
      · have hg : shellHalfWidth ≤ |freeTransverseEnergy 1 1 β (fun i => n i.succ)-e| :=
          (lt_of_not_ge (fun h => hs ((sourceShellSet_mem_iff e β n).mpr ⟨hn,h⟩))).le
        have h := hRow f n hn
        change ((freeTransverseEnergy 1 1 β (fun i => n i.succ)-e:ℝ):ℂ)*
          mFourierCoeff (C f) n = mFourierCoeff y n at h
        rw [← h,norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      · simp [hc0 n hn]
  have hxy : shellHalfWidth*‖x‖ ≤ ‖y‖ := by
    simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,
      LinearIsometryEquiv.norm_map] using hD
  have hPf : ‖P f‖ ≤ ‖f‖ := ((P.le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (finiteAxialTrace_norm_le _) (norm_nonneg _))).trans_eq (one_mul _)
  have hYf : ‖Y f‖ ≤ 10*‖f‖ :=
    (Y.le_opNorm f).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have hBYf : ‖B (Y f)‖ ≤ 30*(10*‖f‖) :=
    (B.le_opNorm _).trans (mul_le_mul hB hYf (norm_nonneg _) (by norm_num))
  have hy : ‖y‖ ≤ 301*‖f‖ := by
    have h := norm_sub_le (P f) (B (Y f))
    change ‖y‖ ≤ ‖P f‖+‖B (Y f)‖ at h
    linarith only [h,hPf,hBYf]
  change ‖x‖ ≤ (301/shellHalfWidth)*‖f‖
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hL).mpr
  simpa only [mul_comm ‖x‖] using hxy.trans hy

theorem actualReferenceInverse_left_tail (e : ℝ) (β : TransversePhase) :
    let P := finiteAxialTrace crossingReferenceRows
    let C := P.comp ((actualReferenceValueInverse e β).comp P)
    ‖(1-sourceShellProjection e β).comp C‖ ≤ 301/shellHalfWidth := by
  dsimp only
  let P := finiteAxialTrace crossingReferenceRows
  let V := formGraphValue 0
  let D := actualRetainedEquiv e β
  let R := actualReferenceValueInverse e β
  apply exactTraceShell_tail e β R actualReferenceRowOperator actualReferenceRowOperator_norm_lt_thirty.le
    (actualReferenceInverse_row_norms e β).2
  intro f n hn
  let u := D.symm (V.adjoint (P f))
  have hWeak : retainedPencil e β actualCrossing u = V.adjoint (P f) := by
    rw [← actualRetainedEquiv_toContinuousLinearMap]
    exact D.apply_symm_apply _
  have hV : V u = R (P f) := rfl
  have h := actualRetained_row_equation e β u (P f) hWeak n hn
  rw [hV] at h
  rw [finiteAxialTrace_coeff,ite_eq_left hn]
  have hB := congrArg (fun L : CellL2 →L[ℂ] CellL2 => L (R (P f))) actualReferenceRowOperator_ten_trace
  rw [ContinuousLinearMap.comp_apply] at hB
  rwa [hB]

private theorem retainedAdjoint_inverse_apply (D : formGraph 0 ≃L[ℂ] formGraph 0) (f : formGraph 0) :
    D.toContinuousLinearMap.adjoint (D.symm.toContinuousLinearMap.adjoint f) = f := by
  have h : D.symm.toContinuousLinearMap.comp D.toContinuousLinearMap = 1 := by
    ext u : 1
    exact D.symm_apply_apply u
  have hOne : (1 : formGraph 0 →L[ℂ] formGraph 0).adjoint = 1 := ContinuousLinearMap.adjoint_one
  have hh : D.toContinuousLinearMap.adjoint.comp D.symm.toContinuousLinearMap.adjoint = 1 :=
    (ContinuousLinearMap.adjoint_comp D.symm.toContinuousLinearMap D.toContinuousLinearMap).symm.trans
      ((congrArg ContinuousLinearMap.adjoint h).trans hOne)
  exact congrArg (fun T : formGraph 0 →L[ℂ] formGraph 0 => T f) hh

theorem actualReferenceInverse_adjoint_left_tail (e : ℝ) (β : TransversePhase) :
    let P := finiteAxialTrace crossingReferenceRows
    let C := P.comp ((actualReferenceValueInverse e β).adjoint.comp P)
    ‖(1-sourceShellProjection e β).comp C‖ ≤ 301/shellHalfWidth := by
  dsimp only
  let P := finiteAxialTrace crossingReferenceRows
  let V := formGraphValue 0
  let D := actualRetainedEquiv e β
  let R := (actualReferenceValueInverse e β).adjoint
  apply exactTraceShell_tail e β R actualReferenceAdjointRowOperator
    actualReferenceAdjointRowOperator_norm_lt_thirty.le (actualReferenceInverse_adjoint_row_norms e β).2
  intro f n hn
  let u := D.symm.toContinuousLinearMap.adjoint (V.adjoint (P f))
  have hWeak : (retainedPencil e β actualCrossing).adjoint u = V.adjoint (P f) := by
    rw [← actualRetainedEquiv_toContinuousLinearMap]
    exact retainedAdjoint_inverse_apply D _
  have hV : V u = R (P f) := by
    simp only [R,actualReferenceValueInverse,valueSpaceReferenceInverse,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply]
    rfl
  have h := actualRetained_adjoint_row_equation e β u (P f) hWeak n hn
  rw [hV] at h
  rw [finiteAxialTrace_coeff,ite_eq_left hn]
  have hB := congrArg (fun L : CellL2 →L[ℂ] CellL2 => L (R (P f))) actualReferenceAdjointRowOperator_ten_trace
  rw [ContinuousLinearMap.comp_apply] at hB
  rwa [hB]

theorem actualReferenceInverse_right_tail (e : ℝ) (β : TransversePhase) :
    let P := finiteAxialTrace crossingReferenceRows
    let C := P.comp ((actualReferenceValueInverse e β).comp P)
    ‖C*(1-sourceShellProjection e β)‖ ≤ 301/shellHalfWidth := by
  let P := finiteAxialTrace crossingReferenceRows
  let R := actualReferenceValueInverse e β
  let C := P.comp (R.comp P)
  let χ := sourceShellProjection e β
  have hχ : χ.adjoint = χ := constantFiniteHopShellProjection_adjoint _ _ _ _ _ _
  apply referenceInverse_shell_tail_right_of_adjoint C χ hχ
  have hC : C.adjoint = P.comp (R.adjoint.comp P) := by
    simp only [C,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc,P,finiteAxialTrace_adjoint]
  rw [hC]
  exact actualReferenceInverse_adjoint_left_tail e β

private theorem retainedPencilEquiv_congr (e : ℝ) (β : TransversePhase) {K K' : CellL2 →L[ℂ] CellL2}
    (h : K = K') (hi : Function.Injective (retainedPencil e β K))
    (hi' : Function.Injective (retainedPencil e β K')) :
    retainedPencilEquiv e β K hi = retainedPencilEquiv e β K' hi' := by
  subst K'
  rfl

/-- The actual fixed Class 49 tensor has no flat physical energy at or
above the literal Class 56 cutoff. -/
theorem noFlatOn_physicalCutoff : NoFlatOn Class49.tensor.field (Ici physicalCutoff) := by
  apply noFlatOn_explicitCutoff_of_retained_row_comparisons (F := CellL2)
  intro e _ β _ hContacts
  let P := finiteAxialTrace crossingReferenceRows
  let χ := sourceShellProjection e β
  have hLoc : P.comp (actualCrossing.comp P) = actualCrossing := actualCrossing_trace_localized
  have hi : Function.Injective (retainedPencil e β (P.comp (actualCrossing.comp P))) := by
    rw [hLoc]
    exact retainedPencil_actualCrossing_injective e β
  refine ⟨P,P,actualCrossing,χ,hi,constantFiniteHopShellProjection_norm_le _ _ _ _ _ _,
    actualCrossing_norm_lt_twelveFifths.le,?_,?_⟩
  · change χ.comp (actualCrossing.comp χ) = 0
    exact actualCrossing_shellCompression_eq_zero e β hContacts
  · dsimp only
    have hD : retainedPencilEquiv e β (P.comp (actualCrossing.comp P)) hi = actualRetainedEquiv e β :=
      retainedPencilEquiv_congr e β hLoc hi (retainedPencil_actualCrossing_injective e β)
    rw [hD]
    exact ⟨(actualReferenceInverse_row_norms e β).1,actualReferenceInverse_left_tail e β,
      actualReferenceInverse_right_tail e β⟩

end PeriodicAcoustic.Class56
