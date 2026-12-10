import PeriodicAcoustic.Class38AxialRowForcing
import PeriodicAcoustic.Class37TransversePotential

/-! For a constant transverse matrix, the physical bridge-row tail bound
follows directly from the diagonal Fourier equation and Parseval. -/

noncomputable section

open Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem transverseSectorForcing_coeff (r : ℤ) (f : CellL2) (n : Index) (hn : n 0 = r) :
    mFourierCoeff (transverseSectorForcing r f) (fun j => n j.succ) = mFourierCoeff f n := by
  unfold transverseSectorForcing
  rw [transverseL2Restriction_coeff,charMul_coeff]
  have he : padTransverseFrequency (fun j => n j.succ) - (-axialSectorCharacter r) = n := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [padTransverseFrequency,axialSectorCharacter,hn]
    · simp [padTransverseFrequency,axialSectorCharacter]
  rw [he,axialL2Projection_coeff,ite_eq_left hn]

theorem transverseSectorRestriction_value (b c : TransversePhase) (r : ℤ) (u : formGraph 0) :
    (transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)).val =
      transverseSectorForcing r (formGraphValue 0 u) := by
  unfold transverseSectorRestriction transverseSectorForcing
  change transverseL2Restriction (shiftedAxialGauge b c r (fibreChart (linkedPhase b c 0) u)).val = _
  rw [shiftedAxialGauge_value,axialFormProjection_value,chart_value]

/-- Each physical Fourier row at the retained axial label has the exact free
transverse denominator and the bounded axial row residual. -/
theorem constant_finiteDegree_axialRow_fourier_equation
    (α : Cell → ℝ) (hα : Continuous α) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    {M N : ℕ} (hdeg : AxialProfileDegree M α) (r : ℤ) (hr : |r| ≤ (N : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexFormPencil (stationaryField α (fun _ => G) c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    (n : Index) (hn : n 0 = r) :
    ((freeTransverseEnergy G (2*Real.pi) (shiftedTransversePhase b c r) (fun j => n j.succ)-E : ℝ) : ℂ) *
      mFourierCoeff (formGraphValue 0 u) n =
      mFourierCoeff (f-finiteDegreeAxialRowCoupling N M s α hα (formGraphValue 0 u)) n := by
  let b₂ := shiftedTransversePhase b c r
  let C := finiteDegreeAxialRowCoupling N M s α hα
  let u₂ := transverseSectorRestriction b c r (fibreChart (linkedPhase b c 0) u)
  let f₂ := transverseSectorForcing r (f-C (formGraphValue 0 u))
  let m : TransverseIndex := fun j => n j.succ
  have h := finiteDegree_axialRow_weak_equation α hα (fun _ => G) (fun _ _ => continuous_const)
    (fun _ => hGsym) b c hA hB E s hdeg r hr u f hweak (transversePlaneWave b₂ m)
  change transverseWeakForm (fun _ => G) (transversePlaneWave b₂ m) u₂ =
    inner ℂ (transversePlaneWave b₂ m).val (f₂+(E : ℂ) • u₂.val) at h
  rw [transverseWeakForm_const_mode_test G hGsym, inner_add_right, inner_smul_right] at h
  simp only [transversePlaneWave,← HilbertBasis.repr_apply_apply,mFourierBasis_repr] at h
  rw [show u₂.val = transverseSectorForcing r (formGraphValue 0 u) from transverseSectorRestriction_value b c r u,
    show mFourierCoeff f₂ m = mFourierCoeff (f-C (formGraphValue 0 u)) n from transverseSectorForcing_coeff r _ n hn,
    show mFourierCoeff (transverseSectorForcing r (formGraphValue 0 u)) m =
      mFourierCoeff (formGraphValue 0 u) n from transverseSectorForcing_coeff r _ n hn] at h
  push_cast
  linear_combination h

/-- The actual `r`-row outside the constant transverse shell has its
physical `L²` norm controlled by the bounded forcing divided by the shell
radius. The mask is specified by its Fourier action, so this also applies
to a single row of the joint bridge shell. -/
theorem constant_finiteDegree_axialRow_tail_norm_le
    (α : Cell → ℝ) (hα : Continuous α) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hGsym : ∀ i j, G i j = G j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α (fun _ => G) c))
    (hB : BoundedField (stationaryField 0 (fun _ => G) c)) (E : ℝ) (s : ℂ)
    {M N : ℕ} (hdeg : AxialProfileDegree M α) (r : ℤ) (hr : |r| ≤ (N : ℤ))
    (u : formGraph 0) (f : CellL2)
    (hweak : ∀ v : formGraph 0, axialProjection r v = v →
      inner ℂ v (complexFormPencil (stationaryField α (fun _ => G) c) hA E
        (alignedShift (linkedPhase b c 0) (linkedDirection c) s) u) =
      inner ℂ (formGraphValue 0 v) f)
    {L : ℝ} (hL : 0 ≤ L) (w : CellL2)
    (hw : ∀ n : Index, mFourierCoeff w n = if n 0 = r ∧
      (fun j => n j.succ) ∉ freeTransverseShell G (2*Real.pi) E L (shiftedTransversePhase b c r) then
        mFourierCoeff (formGraphValue 0 u) n else 0) :
    L * ‖w‖ ≤ ‖f‖+(‖axialProfileMultiplier α hα‖*(2*Real.pi*N+‖s‖)*(2*Real.pi*(N+M)+‖s‖))*‖formGraphValue 0 u‖ := by
  classical
  let C := finiteDegreeAxialRowCoupling N M s α hα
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
      have hf := constant_finiteDegree_axialRow_fourier_equation α hα G hGsym b c hA hB E s hdeg r hr u f hweak n hn.1
      change _ = mFourierCoeff F n at hf
      rw [← hf,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL he 2) (sq_nonneg _)
    · simp only [norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
      exact sq_nonneg _
  refine hbound.trans ((norm_sub_le _ _).trans ?_)
  apply add_le_add_right
  exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (finiteDegreeAxialRowCoupling_opNorm_le N M s α hα) (norm_nonneg _))

end PeriodicAcoustic.Class38
