import PeriodicAcoustic.Class37SmoothOuterCross
import Mathlib.Analysis.Normed.Group.Tannery

/-! The signed imaginary weak form keeps the two axial anticommutator
diagonals and precisely twice the imaginary part of the real crossing. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem axialMultiplier_inner_conj (α : Cell → ℝ) (hα : Continuous α) (f g : CellL2) :
    conj (inner ℂ f (axialProfileMultiplier α hα g)) = inner ℂ g (axialProfileMultiplier α hα f) := by
  rw [inner_conj_symm,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
    fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 g] with x hf hg
  change inner ℂ ((axialProfileMultiplier α hα g) x) (f x) = inner ℂ (g x) ((axialProfileMultiplier α hα f) x)
  change (axialProfileMultiplier α hα f) x = (α x : ℂ)*f x at hf
  change (axialProfileMultiplier α hα g) x = (α x : ℂ)*g x at hg
  rw [hf,hg]
  simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  ring

private def axialCrossAnticommutator (T : CellL2 →L[ℂ] CellL2) (v u : formGraph 0) : ℂ :=
  inner ℂ (formGraphGrad 0 0 v) (T (formGraphValue 0 u)) +
    inner ℂ (formGraphValue 0 v) (T (formGraphGrad 0 0 u))

private theorem axialShiftedMomentum_cross_im (T : CellL2 →L[ℂ] CellL2) (τ : ℝ) (v u : formGraph 0) :
    (inner ℂ (axialShiftedMomentum (conj ((τ : ℂ)*Complex.I)) v)
      (T (axialShiftedMomentum ((τ : ℂ)*Complex.I) u))).im =
      (axialRealCrossForm T τ v u).im+τ*(axialCrossAnticommutator T v u).re := by
  simp only [axialShiftedMomentum,axialRealCrossForm,axialCrossAnticommutator,map_add,map_smul,
    inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,Complex.conj_conj,
    Complex.add_im,Complex.add_re,Complex.sub_im,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,pow_two]
  ring

private theorem axialRealCrossForm_reverse_im (α : Cell → ℝ) (hα : Continuous α) (τ : ℝ) (v u : formGraph 0) :
    (axialRealCrossForm (axialProfileMultiplier α hα) τ u v).im =
      -(axialRealCrossForm (axialProfileMultiplier α hα) τ v u).im := by
  have h : conj (axialRealCrossForm (axialProfileMultiplier α hα) τ v u) =
      axialRealCrossForm (axialProfileMultiplier α hα) τ u v := by
    simp only [axialRealCrossForm,map_sub,map_mul,map_pow,Complex.conj_ofReal,axialMultiplier_inner_conj]
  rw [← h,Complex.conj_im]

private theorem axialCrossAnticommutator_reverse_re (α : Cell → ℝ) (hα : Continuous α) (v u : formGraph 0) :
    (axialCrossAnticommutator (axialProfileMultiplier α hα) u v).re =
      (axialCrossAnticommutator (axialProfileMultiplier α hα) v u).re := by
  have h : conj (axialCrossAnticommutator (axialProfileMultiplier α hα) v u) =
      axialCrossAnticommutator (axialProfileMultiplier α hα) u v := by
    simp only [axialCrossAnticommutator,map_add,axialMultiplier_inner_conj]
    exact add_comm _ _
  rw [← h,Complex.conj_re]

/-- The signed test removes the anticommutator part of the opposite-sign
coupling, leaving only the real operator part, without finite bandwidth. -/
theorem stationaryField_outerSign_im_eq_diagonals_add_cross
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E τ : ℝ) {N : ℕ} {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    (inner ℂ (outerAxialSign u) (P u)).im =
      (inner ℂ (positiveAxialPart u) (P (positiveAxialPart u))).im-
      (inner ℂ (negativeAxialPart u) (P (negativeAxialPart u))).im+
      2*(axialRealCrossForm (axialProfileMultiplier α hα) τ (positiveAxialPart u) (negativeAxialPart u)).im := by
  let T := axialProfileMultiplier α hα
  let s := (τ : ℂ)*Complex.I
  let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) s)
  let v := positiveAxialPart u
  let w := negativeAxialPart u
  have hSep : Disjoint (Ioi (N : ℤ)) (Iio (-(N : ℤ))) := by
    apply Set.disjoint_left.mpr
    intro r h₁ h₂
    change (N : ℤ) < r at h₁
    change r < -(N : ℤ) at h₂
    omega
  have hv := positiveAxialPart_outerSupport hu
  have hw := negativeAxialPart_outerSupport hu
  have hP (S U : Set ℤ) {v' w' : formGraph 0} (hSU : Disjoint S U)
      (hvs : AxialL2SupportedOn S (formGraphValue 0 v')) (hws : AxialL2SupportedOn U (formGraphValue 0 w')) :
      (inner ℂ v' (P w')).im = (axialRealCrossForm T τ v' w').im+τ*(axialCrossAnticommutator T v' w').re := by
    dsimp only [P]
    rw [stationaryField_linkedPencil_axial_split α hα G hG b c hA hB E s,
      transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c hB E _ hSU hvs hws,zero_add]
    exact axialShiftedMomentum_cross_im T τ v' w'
  have hCross₁ := hP _ _ hSep hv hw
  have hCross₂ := hP _ _ hSep.symm hw hv
  change (inner ℂ v (P w)).im = (axialRealCrossForm T τ v w).im+τ*(axialCrossAnticommutator T v w).re at hCross₁
  change (inner ℂ w (P v)).im = (axialRealCrossForm T τ w v).im+τ*(axialCrossAnticommutator T w v).re at hCross₂
  change (inner ℂ (v-w) (P u)).im = (inner ℂ v (P v)).im-(inner ℂ w (P w)).im+
    2*(axialRealCrossForm T τ v w).im
  have he : v+w = u := positive_negative_axialParts_sum hu
  conv_lhs => rw [← he]
  simp only [map_add,inner_sub_left,inner_add_right,Complex.add_im,Complex.sub_im]
  rw [hCross₁,hCross₂,axialRealCrossForm_reverse_im α hα τ v w,axialCrossAnticommutator_reverse_re α hα v w]
  ring

/-- A summable first moment guarantees finite crossing budgets. -/
theorem summable_axialOuterCrossEnvelope (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hMom : Summable fun j : ℤ => |(j : ℝ)| * e j) (N : ℕ) : Summable (axialOuterCrossEnvelope N e) := by
  have h := hMom.mul_left (Real.pi+1/(4*Real.pi))
  apply h.of_norm_bounded
  intro j
  unfold axialOuterCrossEnvelope
  split_ifs
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (he j)),mul_assoc]
  · rw [norm_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (he j))

/-- The weighted opposite-sign tail vanishes as the central cutoff grows. -/
theorem tendsto_tsum_axialOuterCrossEnvelope (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hMom : Summable fun j : ℤ => |(j : ℝ)| * e j) :
    Tendsto (fun N => ∑' j, axialOuterCrossEnvelope N e j) atTop (𝓝 0) := by
  have hDom : Summable fun j : ℤ => (Real.pi+1/(4*Real.pi))*(|(j : ℝ)| * e j) := hMom.mul_left _
  have hpoint (j : ℤ) : Tendsto (fun N => axialOuterCrossEnvelope N e j) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j.natAbs] with N hN
    rw [axialOuterCrossEnvelope,ite_eq_right (by omega)]
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ j : ℤ, ‖axialOuterCrossEnvelope N e j‖ ≤
      (Real.pi+1/(4*Real.pi))*(|(j : ℝ)| * e j) := by
    apply Eventually.of_forall
    intro N j
    unfold axialOuterCrossEnvelope
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (he j)),mul_assoc]
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (he j))
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hDom hpoint hbound

end PeriodicAcoustic.Class37
