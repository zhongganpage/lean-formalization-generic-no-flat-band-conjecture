import PeriodicAcoustic.Class35TransverseFibre
import PeriodicAcoustic.Class37FiniteShellResonance
import PeriodicAcoustic.UniformApproximationCertificate

/-! The actual two-dimensional weak Schrödinger fibre with constant
principal part, and its exact Fourier equations. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private def J : TransverseL2 →L[ℂ] CellL2 := transverseL2Lift.toContinuousLinearMap

private theorem norm_J_le_one : ‖J‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖transverseL2Lift u‖ ≤ 1*‖u‖
  rw [transverseL2Lift.norm_map,one_mul]

private theorem norm_compress_le (T : CellL2 →L[ℂ] CellL2) :
    ‖J.adjoint.comp (T.comp J)‖ ≤ ‖T‖ := by
  have hj := norm_J_le_one
  have hj' : ‖J.adjoint‖ ≤ 1 := by simpa only [ContinuousLinearMap.adjoint.norm_map] using hj
  calc
    _ ≤ ‖J.adjoint‖ * ‖T.comp J‖ := J.adjoint.opNorm_comp_le _
    _ ≤ ‖J.adjoint‖ * (‖T‖ * ‖J‖) :=
      mul_le_mul_of_nonneg_left (T.opNorm_comp_le J) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      calc
        _ ≤ 1 * (‖T‖ * ‖J‖) := mul_le_mul_of_nonneg_right hj' (by positivity)
        _ ≤ ‖T‖ := by
          rw [one_mul]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (norm_nonneg T)

private theorem transversePotential_lift_continuous {V : TransverseCell → ℝ} (hV : Continuous V) :
    Continuous fun x : Cell => V (transversePoint x) :=
  hV.comp (continuous_pi fun j => continuous_apply j.succ)

/-- Multiplication by a continuous transverse potential. Its action is
constructed through the isometric constant-in-axis lift and its adjoint. -/
def transversePotential (V : TransverseCell → ℝ) (hV : Continuous V) : TransverseL2 →L[ℂ] TransverseL2 :=
  J.adjoint.comp ((axialProfileMultiplier (V ∘ transversePoint) (transversePotential_lift_continuous hV)).comp J)

/-- The exact weak potential pairing is the integral on the transverse torus. -/
theorem inner_transversePotential (V : TransverseCell → ℝ) (hV : Continuous V) (v u : TransverseL2) :
    inner ℂ v (transversePotential V hV u) =
      ∫ x : TransverseCell, inner ℂ (v x) ((V x : ℂ)*u x) := by
  let K := axialProfileMultiplier (V ∘ transversePoint) (transversePotential_lift_continuous hV)
  let F := fun x : TransverseCell => inner ℂ (v x) ((V x : ℂ)*u x)
  change inner ℂ v (J.adjoint (K (J u))) = ∫ x, F x
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  have hJ (w : TransverseL2) := transverseL2Lift_ae w
  have hK : ∀ᵐ x : Cell ∂volume, K (J u) x = (V (transversePoint x) : ℂ)* (J u) x :=
    fieldEntryCLM_ae _ _ _ _ _
  have heq : ∀ᵐ x : Cell ∂volume, inner ℂ (J v x) (K (J u) x) = F (transversePoint x) := by
    filter_upwards [hJ v,hJ u,hK] with x hv hu hk
    change J v x = v (transversePoint x) at hv
    change J u x = u (transversePoint x) at hu
    rw [hv,hk,hu]
  rw [integral_congr_ae heq]
  have hmeas : AEStronglyMeasurable F (volume : Measure TransverseCell) :=
    (Lp.aestronglyMeasurable v).inner (((Complex.continuous_ofReal.comp hV).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u))
  have hpres := transversePoint_measurePreserving
  rw [← integral_map hpres.aemeasurable (by rwa [hpres.map_eq]),hpres.map_eq]

/-- Entrywise uniform approximation transfers with exactly the same
operator norm error on the two-dimensional physical Hilbert space. -/
theorem transversePotential_sub_norm_le (V W : TransverseCell → ℝ) (hV : Continuous V) (hW : Continuous W)
    {δ : ℝ} (hδ : 0 ≤ δ) (hVW : ∀ x, |V x-W x| ≤ δ) :
    ‖transversePotential V hV - transversePotential W hW‖ ≤ δ := by
  let A := fun (x : Cell) (_ _ : Fin 3) => V (transversePoint x)
  let B := fun (x : Cell) (_ _ : Fin 3) => W (transversePoint x)
  let hA := continuous_boundedField (fun i j => transversePotential_lift_continuous hV : ∀ i j, Continuous (fun x => A x i j))
  let hB := continuous_boundedField (fun i j => transversePotential_lift_continuous hW : ∀ i j, Continuous (fun x => B x i j))
  let T := fieldEntryCLM A hA 0 0 - fieldEntryCLM B hB 0 0
  have hT : ‖T‖ ≤ δ := fieldEntryCLM_sub_norm_le_of_uniform_error A B hA hB hδ
    (fun i j => Filter.Eventually.of_forall (fun x => hVW (transversePoint x))) 0 0
  have he : transversePotential V hV - transversePotential W hW = J.adjoint.comp (T.comp J) := by
    apply ContinuousLinearMap.ext
    intro u
    simp only [transversePotential,sub_apply,ContinuousLinearMap.comp_apply,T,map_sub,axialProfileMultiplier,A,B,
      Function.comp_def]
  rw [he]
  exact (norm_compress_le T).trans hT

/-- Matrix elements are the actual Fourier coefficients of the potential
at the difference between the two plane-wave labels. -/
theorem transversePotential_mode_entry (V : TransverseCell → ℝ) (hV : Continuous V)
    (m n : TransverseIndex) :
    (mFourierBasis (d := Fin 2)).repr (transversePotential V hV (mFourierBasis n)) m =
      mFourierCoeff (fun y => (V y : ℂ)) (m-n) := by
  rw [HilbertBasis.repr_apply_apply,inner_transversePotential]
  unfold mFourierCoeff
  apply integral_congr_ae
  filter_upwards [coeFn_mFourierLp (d := Fin 2) 2 m,coeFn_mFourierLp (d := Fin 2) 2 n] with x hm hn
  rw [coe_mFourierBasis,hm,hn,RCLike.inner_apply,smul_eq_mul,
    show -(m-n) = -m+n by abel,mFourier_add,mFourier_neg]
  ring

/-- A normalized plane wave belongs to the actual transverse Sobolev
form domain at every phase. -/
def transversePlaneWave (b : TransversePhase) (m : TransverseIndex) : TransverseFormVector b where
  val := mFourierBasis m
  grad j := (transverseMomentum b m j : ℂ) • mFourierBasis m
  grad_coeff j n := by
    by_cases h : n = m
    · subst n
      simp only [← mFourierBasis_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    · simp only [← mFourierBasis_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne h,mul_zero]

private theorem transversePlaneWave_lift (b : TransversePhase) (m : TransverseIndex) :
    transverseFormLift b (transversePlaneWave b m) =
      modeVector (linkedPhase b 0 0) (padTransverseFrequency m) := by
  apply formVector_eq_of_val_eq
  exact transverseL2Lift_basis m

/-- The free weak form tested against a plane wave is diagonal with the
correct physical momentum and energy normalization. -/
theorem transverseWeakForm_const_mode_test (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (b : TransversePhase) (m : TransverseIndex) (u : TransverseFormVector b) :
    transverseWeakForm (fun _ => M) (transversePlaneWave b m) u =
      (freeTransverseEnergy M (2*Real.pi) b m : ℂ) * inner ℂ (mFourierBasis m) u.val := by
  let A := constantTransversePadded M
  have hA : ∀ i j, A i j = A j i := by
    have h := stationaryField_symmetric (fun _ => 0) (fun _ => M) 0 (fun _ => hMsym) 0
    rw [constantTransversePadded_field] at h
    exact h
  rw [← transverseWeakForm_lift (fun _ => M) (fun _ _ => continuous_const) (transversePlaneWave b m) u,
    transversePlaneWave_lift, constantTransversePadded_field M]
  have hfield : (fun _ => A) = (constantTensor A hA).field := by
    funext x i j
    exact (constantTensor_field A hA x i j).symm
  rw [hfield,constantTensor_mode_test,constantTransversePadded_energy]
  change (_ : ℂ)*inner ℂ (mFourierBasis (padTransverseFrequency m)) (transverseL2Lift u.val) = _
  rw [← transverseL2Lift_basis,transverseL2Lift.inner_map_map]
  rfl

/-- Presence for the two-dimensional weak Schrödinger fibre. -/
def TransverseSchrodingerPresent (M : Matrix (Fin 2) (Fin 2) ℝ)
    (V : TransverseCell → ℝ) (hV : Continuous V) (b : TransversePhase) (E : ℝ) : Prop :=
  ∃ u : TransverseFormVector b, u.val ≠ 0 ∧ ∀ v : TransverseFormVector b,
    transverseWeakForm (fun _ => M) v u + inner ℂ v.val (transversePotential V hV u.val) =
      (E : ℂ)*inner ℂ v.val u.val

/-- The true weak eigen-equation implies the diagonal Fourier residual
identity for every mode, including outside any chosen free shell. -/
theorem transverseSchrodingerPresent_has_diagonal_residual (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (V : TransverseCell → ℝ) (hV : Continuous V)
    (b : TransversePhase) (E : ℝ) (hp : TransverseSchrodingerPresent M V hV b E) :
    ∃ u : TransverseL2, u ≠ 0 ∧ ∀ n : TransverseIndex,
      ((freeTransverseEnergy M (2*Real.pi) b n-E : ℝ) : ℂ) * (mFourierBasis (d := Fin 2)).repr u n +
        (mFourierBasis (d := Fin 2)).repr (transversePotential V hV u) n = 0 := by
  obtain ⟨u,hu,h⟩ := hp
  refine ⟨u.val,hu,fun n => ?_⟩
  have hh := h (transversePlaneWave b n)
  rw [transverseWeakForm_const_mode_test M hMsym] at hh
  simp only [transversePlaneWave,← HilbertBasis.repr_apply_apply] at hh
  push_cast
  linear_combination hh

end PeriodicAcoustic.Class37
