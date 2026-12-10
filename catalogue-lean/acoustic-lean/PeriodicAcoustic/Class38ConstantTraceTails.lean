import PeriodicAcoustic.Class38ConstantBridgeShell
import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.Class38BridgeNorm

/-! Fourier row estimates for the tails of the constant-transverse
reference inverse and its conjugate-height adjoint. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Classical InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- A common row bound for degree two, axial labels ±1 and heights at most one. -/
def degreeTwoAxialRowCap (A : ℝ) : ℝ :=
  A*(2*Real.pi+1)*(2*Real.pi*3+1)

private theorem constantDegreeTwoBridgeShell_rowComplement_coeff
    (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ) (b c : TransversePhase)
    {r : ℤ} (hr : r = -1 ∨ r = 1) (f : CellL2) (n : Index) :
    mFourierCoeff ((1-constantDegreeTwoBridgeShellProjection M E L b c)
      (axialL2Projection r f)) n =
      if n 0 = r ∧ (fun j => n j.succ) ∉ freeTransverseShell M (2*Real.pi) E L
        (shiftedTransversePhase b c r) then mFourierCoeff f n else 0 := by
  rw [sub_apply,one_apply_eq_self,← coefficientCLM_apply,map_sub]
  simp only [coefficientCLM_apply,constantDegreeTwoBridgeShellProjection_coeff,axialL2Projection_coeff]
  by_cases hn : n 0 = r
  · have hS : n ∈ constantDegreeTwoBridgeShell M E L b c ↔
        (fun j => n j.succ) ∈ freeTransverseShell M (2*Real.pi) E L (shiftedTransversePhase b c r) := by
      change (_ ∧ _) ↔ _
      rw [hn]
      simp only [hr,true_and]
    simp only [hn, true_and, ite_true, hS]
    split_ifs <;> simp_all
  · simp [hn]

/-- The two bounded physical row equations control the right inverse tail.
For each row, only the solution on its own half is needed. -/
theorem constantDegreeTwoBridge_rightTail_opNorm_le
    (α : Cell → ℝ) (hα : Continuous α) (hdeg : AxialProfileDegree 2 α)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => M) c))
    (hB : BoundedField (stationaryField 0 (fun _ => M) c)) (E : ℝ) (s : ℂ) (hs : ‖s‖ ≤ 1)
    {A ρ L : ℝ} (hA₀ : 0 ≤ A) (hαcap : ‖axialProfileMultiplier α hα‖ ≤ A)
    (hρ : 0 ≤ ρ) (hL : 0 < L) (R : CellL2 →L[ℂ] CellL2)
    (hrows : ∀ f : CellL2, ∀ r : ℤ, r = -1 ∨ r = 1 →
      ∃ u : formGraph 0, ‖formGraphValue 0 u‖ ≤ ρ*‖f‖ ∧
        axialL2Projection r (formGraphValue 0 u) = axialL2Projection r (R f) ∧
        ∀ v : formGraph 0, axialProjection r v = v →
          inner ℂ v (complexFormPencil (stationaryField α (fun _ => M) c) hA E
            (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
            inner ℂ (formGraphValue 0 v) f) :
    ‖(1-constantDegreeTwoBridgeShellProjection M E L b c).comp (degreeTwoAxialBridgeTrace.comp R)‖ ≤
      2*(1+degreeTwoAxialRowCap A*ρ)/L := by
  let χ := constantDegreeTwoBridgeShellProjection M E L b c
  let J := degreeTwoAxialRowCap A
  have hJ : 0 ≤ J := by dsimp only [J,degreeTwoAxialRowCap]; positivity
  have hcap : ‖axialProfileMultiplier α hα‖*(2*Real.pi*(1 : ℕ)+‖s‖)*
      (2*Real.pi*((1 : ℕ)+2)+‖s‖) ≤ J := by
    dsimp only [J,degreeTwoAxialRowCap]
    norm_num
    gcongr
  have hrow (f : CellL2) (r : ℤ) (hr : r = -1 ∨ r = 1) :
      L*‖(1-χ) (axialL2Projection r (R f))‖ ≤ (1+J*ρ)*‖f‖ := by
    obtain ⟨u,hu,hRu,hweak⟩ := hrows f r hr
    let w := (1-χ) (axialL2Projection r (R f))
    have hw' : w = (1-χ) (axialL2Projection r (formGraphValue 0 u)) := by rw [hRu]
    have hw (n : Index) : mFourierCoeff w n = if n 0 = r ∧
        (fun j => n j.succ) ∉ freeTransverseShell M (2*Real.pi) E L (shiftedTransversePhase b c r) then
          mFourierCoeff (formGraphValue 0 u) n else 0 := by
      rw [hw']
      exact constantDegreeTwoBridgeShell_rowComplement_coeff M E L b c hr _ n
    have hr₁ : |r| ≤ (1 : ℤ) := by rcases hr with rfl | rfl <;> norm_num
    have hv := constant_finiteDegree_axialRow_tail_norm_le α hα M hMsym b c hA hB E s
      (N := 1) hdeg r hr₁ u f hweak hL.le w hw
    calc
      L*‖w‖ ≤ _ := hv
      _ ≤ ‖f‖+J*(ρ*‖f‖) :=
        add_le_add le_rfl (mul_le_mul hcap hu (norm_nonneg _) hJ)
      _ = _ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,degreeTwoAxialBridgeTrace_eq_sum,
    add_apply,map_add]
  change ‖(1-χ) (axialL2Projection 1 (R f))+(1-χ) (axialL2Projection (-1) (R f))‖ ≤ _
  apply le_of_mul_le_mul_left _ hL
  calc
    _ ≤ L*(‖(1-χ) (axialL2Projection 1 (R f))‖+‖(1-χ) (axialL2Projection (-1) (R f))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hL.le
    _ ≤ (1+J*ρ)*‖f‖+(1+J*ρ)*‖f‖ := by
      rw [mul_add]
      exact add_le_add (hrow f 1 (Or.inr rfl)) (hrow f (-1) (Or.inl rfl))
    _ = _ := by
      change _ = L*(2*(1+J*ρ)/L*‖f‖)
      field_simp [hL.ne']
      ring

/-- The left tail has the same bound when the conjugate-height value
inverse is the adjoint of the original value inverse. -/
theorem constantDegreeTwoBridge_leftTail_of_adjoint (M : Matrix (Fin 2) (Fin 2) ℝ) (E L : ℝ)
    (b c : TransversePhase) (R R' : CellL2 →L[ℂ] CellL2) (hR : R.adjoint = R') {d : ℝ}
    (h : ‖(1-constantDegreeTwoBridgeShellProjection M E L b c).comp (degreeTwoAxialBridgeTrace.comp R')‖ ≤ d) :
    ‖(R.comp degreeTwoAxialBridgeTrace).comp (1-constantDegreeTwoBridgeShellProjection M E L b c)‖ ≤ d := by
  let χ := constantDegreeTwoBridgeShellProjection M E L b c
  let P := degreeTwoAxialBridgeTrace
  have he : ((R.comp P).comp (1-χ)).adjoint = (1-χ).comp (P.comp R') := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,map_sub,
      ContinuousLinearMap.adjoint_one,
      constantDegreeTwoBridgeShellProjection_adjoint,degreeTwoAxialBridgeTrace_adjoint,hR]
  calc
    _ = ‖((R.comp P).comp (1-χ)).adjoint‖ := (ContinuousLinearMap.adjoint.norm_map _).symm
    _ = _ := congrArg norm he
    _ ≤ d := h

end PeriodicAcoustic.Class38
