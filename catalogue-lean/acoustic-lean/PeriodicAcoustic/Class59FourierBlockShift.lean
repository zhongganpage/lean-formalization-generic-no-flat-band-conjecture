import PeriodicAcoustic.Class59ResonantComponents
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! A bounded shift of transverse Fourier coefficients with Hilbert-space blocks. -/

noncomputable section

open scoped ENNReal

namespace PeriodicAcoustic.Class59

variable {V : Type*} [NormedAddCommGroup V]

abbrev TransverseBlockL2 (V : Type*) [NormedAddCommGroup V] :=
  lp (fun _ : TransverseMode => V) 2

theorem transverseBlock_summable_sq (u : TransverseBlockL2 V) :
    Summable fun m => ‖u m‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp u.property

theorem transverseBlock_norm_sq (u : TransverseBlockL2 V) :
    ‖u‖ ^ 2 = ∑' m, ‖u m‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) u

variable [InnerProductSpace ℂ V]

private def blockShiftValue (q : TransverseMode) (w : TransverseMode → V →L[ℂ] V)
    (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C) (u : TransverseBlockL2 V) : TransverseBlockL2 V := by
  let c (m : TransverseMode) := w m (u (m-q))
  have hInjective : Function.Injective (fun m : TransverseMode => m-q) :=
    fun _ _ h => sub_left_inj.mp h
  have hSum := (transverseBlock_summable_sq u).comp_injective hInjective
  refine ⟨c,memℓp_gen ?_⟩
  have h : Summable (fun m => ‖c m‖ ^ 2) :=
    (hSum.mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun m => by
      dsimp only [c,Function.comp_def]
      rw [← mul_pow]
      have h := (w m).le_of_opNorm_le (hC m) (u (m-q))
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h

private theorem blockShiftValue_apply (q : TransverseMode)
    (w : TransverseMode → V →L[ℂ] V) (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C)
    (u : TransverseBlockL2 V) (m : TransverseMode) :
    blockShiftValue q w C hC u m = w m (u (m-q)) := rfl

private theorem blockShiftValue_norm_le (q : TransverseMode)
    (w : TransverseMode → V →L[ℂ] V) (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C)
    (u : TransverseBlockL2 V) : ‖blockShiftValue q w C hC u‖ ≤ C*‖u‖ := by
  have hCn := (norm_nonneg _).trans (hC 0)
  have hInjective : Function.Injective (fun m : TransverseMode => m-q) :=
    fun _ _ h => sub_left_inj.mp h
  have hSum := (transverseBlock_summable_sq u).comp_injective hInjective
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCn (norm_nonneg _))).mp
  calc
    _ = ∑' m, ‖blockShiftValue q w C hC u m‖^2 :=
      transverseBlock_norm_sq _
    _ ≤ ∑' m, C^2*‖u (m-q)‖^2 := by
      apply (transverseBlock_summable_sq _).tsum_le_tsum _ (hSum.mul_left _)
      intro m
      rw [blockShiftValue_apply]
      change ‖w m (u (m-q))‖^2 ≤ C^2*‖u (m-q)‖^2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((w m).le_of_opNorm_le (hC m) (u (m-q))) 2
    _ = (C*‖u‖)^2 := by
      rw [tsum_mul_left,mul_pow,transverseBlock_norm_sq u]
      congr 1
      have h := (Equiv.addRight (-q)).tsum_eq (fun m : TransverseMode => ‖u m‖^2)
      change (∑' m : TransverseMode, ‖u (m + -q)‖^2) = _ at h
      simpa only [sub_eq_add_neg] using h

/-- A transverse shift with one coefficient operator on each output row. -/
def transverseBlockShift (q : TransverseMode) (w : TransverseMode → V →L[ℂ] V)
    (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C) : TransverseBlockL2 V →L[ℂ] TransverseBlockL2 V :=
  (show TransverseBlockL2 V →ₗ[ℂ] TransverseBlockL2 V from
    { toFun := blockShiftValue q w C hC
      map_add' u v := by
        apply lp.ext
        funext m
        simp only [blockShiftValue_apply,lp.coeFn_add,Pi.add_apply,map_add]
      map_smul' a u := by
        apply lp.ext
        funext m
        simp only [blockShiftValue_apply,lp.coeFn_smul,Pi.smul_apply,map_smul,RingHom.id_apply] }
  ).mkContinuous C (blockShiftValue_norm_le q w C hC)

@[simp] theorem transverseBlockShift_apply (q : TransverseMode)
    (w : TransverseMode → V →L[ℂ] V) (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C)
    (u : TransverseBlockL2 V) (m : TransverseMode) :
    transverseBlockShift q w C hC u m = w m (u (m-q)) := rfl

theorem transverseBlockShift_opNorm_le (q : TransverseMode)
    (w : TransverseMode → V →L[ℂ] V) (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C) :
    ‖transverseBlockShift q w C hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC 0))
    (blockShiftValue_norm_le q w C hC)

open scoped InnerProductSpace in
/-- The adjoint reverses the shift and takes the adjoint of each block. -/
theorem transverseBlockShift_adjoint_apply [CompleteSpace V] (q : TransverseMode)
    (w : TransverseMode → V →L[ℂ] V) (C : ℝ) (hC : ∀ m, ‖w m‖ ≤ C)
    (u : TransverseBlockL2 V) (m : TransverseMode) :
    (transverseBlockShift q w C hC).adjoint u m = (w (m+q)).adjoint (u (m+q)) := by
  classical
  let T := transverseBlockShift q w C hC
  apply ext_inner_left ℂ
  intro v
  have hs : T (lp.single 2 m v) = lp.single 2 (m+q) (w (m+q) v) := by
    apply lp.ext
    funext n
    change transverseBlockShift q w C hC (lp.single 2 m v) n = _
    rw [transverseBlockShift_apply]
    by_cases hn : n = m+q
    · subst n
      rw [add_sub_cancel_right,lp.single_apply_self,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ (fun h => hn (sub_eq_iff_eq_add.mp h)),
        map_zero,lp.single_apply_ne _ _ _ hn]
  change ⟪v,T.adjoint u m⟫_ℂ = _
  calc
    _ = ⟪lp.single 2 m v,T.adjoint u⟫_ℂ := (lp.inner_single_left m v (T.adjoint u)).symm
    _ = ⟪T (lp.single 2 m v),u⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T _ _
    _ = ⟪lp.single 2 (m+q) (w (m+q) v),u⟫_ℂ := by rw [hs]
    _ = ⟪w (m+q) v,u (m+q)⟫_ℂ := lp.inner_single_left _ _ _
    _ = _ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

end PeriodicAcoustic.Class59
