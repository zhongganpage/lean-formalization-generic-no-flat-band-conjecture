import PeriodicAcoustic.Class37PaddedTransversePotential
import PeriodicAcoustic.AxialProductInvariance

/-! A transverse potential lifted as ordinary three-dimensional
multiplication agrees with the two-dimensional weak fibre below the
first nonzero axial threshold, reduced by the multiplier norm. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem continuous_transversePotentialLift {V : TransverseCell → ℝ} (hV : Continuous V) :
    Continuous (V ∘ transversePoint) :=
  hV.comp (continuous_pi fun j => continuous_apply j.succ)

/-- Ordinary multiplication by the transverse potential in every axial sector. -/
def fullTransversePotential (V : TransverseCell → ℝ) (hV : Continuous V) : CellL2 →L[ℂ] CellL2 :=
  potentialOperator (V ∘ transversePoint) (continuous_boundedPotential (continuous_transversePotentialLift hV))

theorem fullTransversePotential_ae (V : TransverseCell → ℝ) (hV : Continuous V) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), fullTransversePotential V hV u x = (V (transversePoint x) : ℂ)*u x :=
  potentialOperator_ae _ _ u

theorem fullTransversePotential_commutes_axial (V : TransverseCell → ℝ) (hV : Continuous V)
    (r : ℤ) (f : CellL2) :
    fullTransversePotential V hV (axialL2Projection r f) = axialL2Projection r (fullTransversePotential V hV f) := by
  unfold fullTransversePotential potentialOperator
  apply fieldEntryCLM_commutes_axial
  apply axiallyInvariant_of_independent
  intro x y h
  have he : transversePoint x = transversePoint y := funext fun i => h i.succ (Fin.succ_ne_zero _)
  simp only [Function.comp_apply,he]

private theorem l2_eq_of_mFourierCoeff {f g : CellL2}
    (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem axialL2Projection_zero_fixes_lift (f : TransverseL2) :
    axialL2Projection 0 (transverseL2Lift f) = transverseL2Lift f := by
  apply l2_eq_of_mFourierCoeff
  intro n
  by_cases h : n 0 = 0
  · rw [axialL2Projection_coeff,ite_eq_left h]
  · rw [axialL2Projection_coeff,ite_eq_right h,transverseL2Lift_coeff_off_axial_zero _ h]

/-- The ordinary multiplier transports exactly the transverse weak
potential on the zero-axial subspace. -/
theorem fullTransversePotential_apply_lift (V : TransverseCell → ℝ) (hV : Continuous V) (u : TransverseL2) :
    fullTransversePotential V hV (transverseL2Lift u) = transverseL2Lift (transversePotential V hV u) := by
  let J := transverseL2Lift.toContinuousLinearMap
  let W := fullTransversePotential V hV
  let f := W (transverseL2Lift u)
  have hfix : axialL2Projection 0 f = f := by
    rw [show axialL2Projection 0 f = W (axialL2Projection 0 (transverseL2Lift u)) from
      (fullTransversePotential_commutes_axial V hV 0 _).symm,axialL2Projection_zero_fixes_lift]
  have hOff (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff f n = 0 := by
    rw [← hfix,axialL2Projection_coeff,ite_eq_right hn]
  let v := transverseL2Restriction f
  have hv : transverseL2Lift v = f := transverseL2Lift_restriction f hOff
  have hVeq : transversePotential V hV u = J.adjoint f := rfl
  have hJ (q : TransverseL2) : J.adjoint (transverseL2Lift q) = q := by
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact transverseL2Lift.inner_map_map q z
  rw [hVeq,← hv,hJ]
  exact hv.symm

theorem paddedTransverseMatrix_modeEnergy_ge_axialThreshold (a : ℝ) (ha : 0 ≤ a)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z)
    (b : TransversePhase) {n : Index} (hn : n 0 ≠ 0) :
    a*(2*Real.pi)^2 ≤ constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n := by
  have hr : (1 : ℝ) ≤ |(n 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hs : (1 : ℝ) ≤ (n 0 : ℝ)^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hr 2
  have hlow := mul_le_mul_of_nonneg_left hs (show 0 ≤ a*(2*Real.pi)^2 by positivity)
  have hrest := hM₀ (b+transverseLatticeShift (2*Real.pi) (fun j => n j.succ))
  rw [paddedTransverseMatrix_modeEnergy,freeTransverseEnergy,mul_pow,← mul_assoc]
  linarith only [hlow,hrest]

private theorem weak_paddedTransverse_mode_equation (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (b : TransversePhase) (E : ℝ) (W : CellL2 →L[ℂ] CellL2)
    (u : FormVector (linkedPhase b 0 0))
    (heq : ∀ v : FormVector (linkedPhase b 0 0),
      weakForm (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field v u +
        inner ℂ v.val (W u.val) = (E : ℂ)*inner ℂ v.val u.val) (n : Index) :
    ((constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n-E : ℝ) : ℂ) *
        mFourierCoeff u.val n = -mFourierCoeff (W u.val) n := by
  have h := heq (modeVector (linkedPhase b 0 0) n)
  rw [constantTensor_mode_test] at h
  change (_ : ℂ)*inner ℂ (mFourierBasis n) u.val + inner ℂ (mFourierBasis n) (W u.val) =
    (E : ℂ)*inner ℂ (mFourierBasis n) u.val at h
  rw [← HilbertBasis.repr_apply_apply,← HilbertBasis.repr_apply_apply,mFourierBasis_repr,mFourierBasis_repr] at h
  push_cast
  linear_combination h

/-- Any bounded operator that leaves the axial zero sector invariant
forces an eigenvector to lie in that sector below the strict norm gap. -/
theorem paddedTransverse_weak_state_supported_zero_of_gap (a : ℝ) (ha : 0 ≤ a)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z)
    (W : CellL2 →L[ℂ] CellL2)
    (hW : ∀ f : CellL2, axialL2Projection 0 f = f → axialL2Projection 0 (W f) = W f)
    (b : TransversePhase) {E : ℝ} (hE : E < a*(2*Real.pi)^2-‖W‖)
    (u : FormVector (linkedPhase b 0 0))
    (heq : ∀ v : FormVector (linkedPhase b 0 0),
      weakForm (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field v u +
        inner ℂ v.val (W u.val) = (E : ℂ)*inner ℂ v.val u.val) :
    ∀ n : Index, n 0 ≠ 0 → mFourierCoeff u.val n = 0 := by
  let P := axialL2Projection 0
  let f := u.val
  let g := f-P f
  let d := a*(2*Real.pi)^2-E
  let F (n : Index) := constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n
  have hD : ‖W‖ < d := by dsimp [d]; linarith only [hE]
  have hD₀ : 0 < d := (norm_nonneg _).trans_lt hD
  have hp (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff (P f) n = 0 := by
    rw [axialL2Projection_coeff,ite_eq_right hn]
  have hg0 (n : Index) (hn : n 0 = 0) : mFourierCoeff g n = 0 := by
    rw [← coefficientCLM_apply n g]
    change coefficientCLM n (f-P f) = 0
    rw [map_sub,coefficientCLM_apply,coefficientCLM_apply,
      axialL2Projection_coeff,ite_eq_left hn,sub_self]
  have hg (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff g n = mFourierCoeff f n := by
    rw [← coefficientCLM_apply n g]
    change coefficientCLM n (f-P f) = mFourierCoeff f n
    rw [map_sub,coefficientCLM_apply,coefficientCLM_apply,hp n hn,sub_zero]
  have hWp : P (W (P f)) = W (P f) := hW (P f) (axialL2Projection_idempotent 0 f)
  have hWpCoeff (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff (W (P f)) n = 0 := by
    rw [← hWp,axialL2Projection_coeff,ite_eq_right hn]
  have hWg (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff (W g) n = mFourierCoeff (W f) n := by
    dsimp [g]
    rw [map_sub,← coefficientCLM_apply,map_sub,coefficientCLM_apply,coefficientCLM_apply,hWpCoeff n hn,sub_zero]
  have hsq : d^2*‖g‖^2 ≤ ‖W g‖^2 := by
    rw [← mass_eq_norm g,← mass_eq_norm (W g),mass,mass,← tsum_mul_left]
    apply ((hasSum_sq_mFourierCoeff g).summable.mul_left _).tsum_le_tsum _ (hasSum_sq_mFourierCoeff (W g)).summable
    intro n
    by_cases hn : n 0 = 0
    · simp [hg0 n hn]
    · have hF : d ≤ F n-E := sub_le_sub_right (paddedTransverseMatrix_modeEnergy_ge_axialThreshold a ha M hM₀ b hn) E
      have hrow := weak_paddedTransverse_mode_equation a M hMsym b E W u heq n
      change ((F n-E : ℝ) : ℂ)*mFourierCoeff f n = -mFourierCoeff (W f) n at hrow
      rw [← hg n hn,← hWg n hn] at hrow
      calc
        _ ≤ (F n-E)^2*‖mFourierCoeff g n‖^2 := by
          exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hD₀.le (hD₀.le.trans hF)).mpr hF) (sq_nonneg _)
        _ = ‖((F n-E : ℝ) : ℂ)*mFourierCoeff g n‖^2 := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
        _ = _ := by rw [hrow,norm_neg]
  have hbound : d*‖g‖ ≤ ‖W g‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by rwa [mul_pow])
  have hzero : g = 0 := by
    by_contra hne
    exact (not_lt_of_ge (hbound.trans (W.le_opNorm g))) (mul_lt_mul_of_pos_right hD (norm_pos_iff.mpr hne))
  intro n hn
  have h := hg n hn
  rw [hzero,← coefficientCLM_apply,map_zero] at h
  exact h.symm

/-- Below the first positive axial level minus the norm of the actual
lifted multiplier, the padded weak fibre and the genuine transverse
Schrödinger fibre have the same spectral presence. -/
theorem fullTransversePotential_present_iff_below (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < a) (hMsym : ∀ i j, M i j = M j i)
    (hM₀ : ∀ z : TransversePhase, 0 ≤ transverseQuadratic M z)
    (V : TransverseCell → ℝ) (hV : Continuous V) (b : TransversePhase) {E : ℝ}
    (hE : E < a*(2*Real.pi)^2-‖fullTransversePotential V hV‖) :
    PresentWithPotential (constantTensor (paddedTransverseMatrix a M) (paddedTransverseMatrix_symm a M hMsym)).field
      (fullTransversePotential V hV) (linkedPhase b 0 0) E ↔ TransverseSchrodingerPresent M V hV b E := by
  let W := fullTransversePotential V hV
  let Z := paddedTransversePotential V hV
  have hE₀ : E < a*(2*Real.pi)^2 := hE.trans_le (sub_le_self _ (norm_nonneg W))
  have hReplace (u : FormVector (linkedPhase b 0 0))
      (hOff : ∀ n : Index, n 0 ≠ 0 → mFourierCoeff u.val n = 0) : W u.val = Z u.val := by
    let v := transverseFormRestriction b u
    have hLift : transverseFormLift b v = u := transverseFormLift_restriction b u hOff
    rw [← hLift]
    change W (transverseL2Lift v.val) = Z (transverseL2Lift v.val)
    rw [fullTransversePotential_apply_lift,paddedTransversePotential_apply_lift]
  rw [← paddedTransversePotential_present_iff_below a M ha hMsym hM₀ V hV b hE₀]
  constructor
  · rintro ⟨u,hu,heq⟩
    have hOff := paddedTransverse_weak_state_supported_zero_of_gap a ha.le M hMsym hM₀ W
      (fun f hf => by rw [← fullTransversePotential_commutes_axial, hf]) b hE u heq
    refine ⟨u,hu,fun v => ?_⟩
    rw [← hReplace u hOff]
    exact heq v
  · rintro ⟨u,hu,heq⟩
    have hOff (n : Index) (hn : n 0 ≠ 0) : mFourierCoeff u.val n = 0 := by
      have hF : E < constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n :=
        hE₀.trans_le (paddedTransverseMatrix_modeEnergy_ge_axialThreshold a ha.le M hM₀ b hn)
      have hd : (((constantModeEnergy (paddedTransverseMatrix a M) (linkedPhase b 0 0) n-E : ℝ) : ℂ)) ≠ 0 := by
        exact_mod_cast (sub_ne_zero.mpr hF.ne')
      have h := weak_paddedTransverse_mode_equation a M hMsym b E Z u heq n
      rw [paddedTransversePotential_coeff_off_axial_zero V hV u.val hn,neg_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hd
    refine ⟨u,hu,fun v => ?_⟩
    rw [hReplace u hOff]
    exact heq v

end PeriodicAcoustic.Class37
