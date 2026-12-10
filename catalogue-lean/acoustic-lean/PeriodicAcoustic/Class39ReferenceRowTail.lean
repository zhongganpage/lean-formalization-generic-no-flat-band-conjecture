import PeriodicAcoustic.Class39ReferencePhysical
import PeriodicAcoustic.Class38ConstantRowShellTail
import PeriodicAcoustic.Class38FiniteTraceTails

/-! An actual smooth weak row has a bounded remainder from the axial
coefficient and the potential. Its free tail follows by Parseval. -/

noncomputable section

open Set UnitAddTorus
open scoped Classical ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class35 Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

def smoothAxialRowForcingTerm (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (W : CellL2 →L[ℂ] CellL2) :
    CellL2 →L[ℂ] CellL2 := (smoothAxialCoupling J (conj s) α hα hαs).adjoint+W

def smoothAxialRowCap (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (W : CellL2 →L[ℂ] CellL2) : ℝ :=
  ‖axialProfileMultiplier α hα‖*(2*Real.pi*J+‖s‖)^2 +
    ‖smoothL2Mul (scalarMomentum 0 (fun x => (α x : ℂ))) (smooth_scalarMomentum hαs 0)‖ *
      (2*Real.pi*J+‖s‖)+‖W‖

theorem smoothAxialRowCap_nonneg (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (W : CellL2 →L[ℂ] CellL2) :
    0 ≤ smoothAxialRowCap J s α hα hαs W := by
  unfold smoothAxialRowCap
  positivity

theorem smoothAxialRowForcingTerm_norm_le (J : ℕ) (s : ℂ) (α : Cell → ℝ) (hα : Continuous α)
    (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (W : CellL2 →L[ℂ] CellL2) :
    ‖smoothAxialRowForcingTerm J s α hα hαs W‖ ≤ smoothAxialRowCap J s α hα hαs W :=
  (norm_add_le _ _).trans
    (add_le_add (smoothAxialCoupling_conj_adjoint_opNorm_le J s α hα hαs) le_rfl)

theorem smooth_axialRow_weak_equation_withPotential
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (s : ℂ)
    (W : CellL2 →L[ℂ] CellL2) {J : ℕ} (r : ℤ) (hr : |r| ≤ (J : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexPencilWithPotential (stationaryField α G c) hA E W
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f) :
    let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
    let f₂ := transverseSectorForcing r (f-smoothAxialRowForcingTerm J s α hα hαs W (formGraphValue 0 u))
    ∀ v : TransverseFormVector (shiftedTransversePhase b c r),
      transverseWeakForm G v u₂ = inner ℂ v.val (f₂+(E : ℂ) • u₂.val) := by
  dsimp only
  intro v₂
  let k := linkedPhase b c 0
  let v := transverseSectorLift b c r v₂
  let p := (fibreChart k).symm v
  let C := smoothAxialRowForcingTerm J s α hα hαs W
  have hpv : fibreChart k p = v := (fibreChart k).apply_symm_apply v
  have hpfix : axialProjection r p = p := by
    apply (fibreChart k).injective
    rw [chart_axialProjection, hpv, axialFormProjection_transverseSectorLift]
  have hpBand : AxialBandSupported J p := by
    intro n hn
    rw [← chart_value k p, hpv]
    apply transverseSectorLift_coeff_eq_zero b c r v₂ n
    intro he
    exact (not_le.mpr hn) (he.symm ▸ hr)
  have hpair := hweak p hpfix
  have hred := transverseReference_axialProjection_pairing G c k hB E r p u
  rw [hpfix] at hred
  rw [inner_complexPencilWithPotential,stationaryField_linkedPencil_axial_split α hα G hGsym b c hA hB E s p u,
    ← smoothAxialCoupling_to_center_pairing s hα hαs hpBand u,hred,inner_formPencil_physical,
    add_assoc,← inner_add_right] at hpair
  change weakForm (stationaryField 0 G c) (fibreChart k p) (fibreChart k (axialProjection r u)) -
    (E : ℂ)*inner ℂ (formGraphValue 0 p) (formGraphValue 0 (axialProjection r u)) +
    inner ℂ (formGraphValue 0 p) (C (formGraphValue 0 u)) = inner ℂ (formGraphValue 0 p) f at hpair
  rw [← chart_value k p, ← chart_value k (axialProjection r u), hpv,
    chart_axialProjection k r u, transverseSectorLift_weakForm G hG, transverseSectorLift_inner_state] at hpair
  have hrew : inner ℂ v.val f - inner ℂ v.val (C (formGraphValue 0 u)) =
      inner ℂ v₂.val (transverseSectorForcing r (f-C (formGraphValue 0 u))) := by
    rw [← inner_sub_right, transverseSectorLift_inner_forcing b c r v₂]
  rw [inner_add_right, inner_smul_right, ← hrew]
  linear_combination hpair

theorem constant_smooth_axialRow_fourier_equation
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    (W : CellL2 →L[ℂ] CellL2) {J : ℕ} (r : ℤ) (hr : |r| ≤ (J : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexPencilWithPotential (stationaryField α (fun _ => G) c) hA E W
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    (n : Index) (hn : n 0 = r) :
    ((freeTransverseEnergy G (2*Real.pi) (shiftedTransversePhase b c r) (fun j => n j.succ)-E : ℝ) : ℂ) *
      mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (f-smoothAxialRowForcingTerm J s α hα hαs W (formGraphValue 0 u)) n := by
  let b₂ := shiftedTransversePhase b c r
  let C := smoothAxialRowForcingTerm J s α hα hαs W
  let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
  let f₂ := transverseSectorForcing r (f-C (formGraphValue 0 u))
  let m : TransverseIndex := fun j => n j.succ
  have h := smooth_axialRow_weak_equation_withPotential α hα hαs (fun _ => G)
    (fun _ _ => continuous_const) (fun _ => hGsym) b c hA hB E s W r hr u f hweak (transversePlaneWave b₂ m)
  change transverseWeakForm (fun _ => G) (transversePlaneWave b₂ m) u₂ =
    inner ℂ (transversePlaneWave b₂ m).val (f₂+(E : ℂ) • u₂.val) at h
  rw [transverseWeakForm_const_mode_test G hGsym,inner_add_right,inner_smul_right] at h
  simp only [transversePlaneWave,← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at h
  rw [show u₂.val = transverseSectorForcing r (formGraphValue 0 u) from transverseSectorRestriction_value b c r u,
    show mFourierCoeff f₂ m = mFourierCoeff (f-C (formGraphValue 0 u)) n from transverseSectorForcing_coeff r _ n hn,
    show mFourierCoeff (transverseSectorForcing r (formGraphValue 0 u)) m =
      mFourierCoeff (formGraphValue 0 u) n from transverseSectorForcing_coeff r _ n hn] at h
  push_cast
  linear_combination h

theorem constant_smooth_axialRow_tail_norm_le
    (α : Cell → ℝ) (hα : Continuous α) (hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    (W : CellL2 →L[ℂ] CellL2) {J : ℕ} (r : ℤ) (hr : |r| ≤ (J : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexPencilWithPotential (stationaryField α (fun _ => G) c) hA E W
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    {L : ℝ} (hL : 0 ≤ L) (w : CellL2)
    (hw : ∀ n : Index, mFourierCoeff w n = if n 0 = r ∧
      (fun j => n j.succ) ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) then
        mFourierCoeff (formGraphValue 0 u) n else 0) :
    L * ‖w‖ ≤ ‖f‖+smoothAxialRowCap J s α hα hαs W*‖formGraphValue 0 u‖ := by
  classical
  let C := smoothAxialRowForcingTerm J s α hα hαs W
  let F := f-C (formGraphValue 0 u)
  have hbound : L*‖w‖ ≤ ‖F‖ := by
    apply (sq_le_sq₀ (mul_nonneg hL (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,← mass_eq_norm w,← mass_eq_norm F,mass,mass,← tsum_mul_left]
    apply Summable.tsum_le_tsum _ ((hasSum_sq_mFourierCoeff w).summable.mul_left (L^2))
      (hasSum_sq_mFourierCoeff F).summable
    intro n
    rw [hw]
    split_ifs with hn
    · have he : L ≤ |freeTransverseEnergy G (2*Real.pi) (shiftedTransversePhase b c r) (fun j => n j.succ)-E| :=
        (lt_of_not_ge hn.2).le
      have hf := constant_smooth_axialRow_fourier_equation α hα hαs G hGsym b c hA hB E s W r hr u f hweak n hn.1
      change _ = mFourierCoeff F n at hf
      rw [← hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL he 2) (sq_nonneg _)
    · simp only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
      exact sq_nonneg _
  refine hbound.trans ((norm_sub_le _ _).trans ?_)
  exact add_le_add le_rfl ((C.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (smoothAxialRowForcingTerm_norm_le J s α hα hαs W) (norm_nonneg _)))

end PeriodicAcoustic.Class39
