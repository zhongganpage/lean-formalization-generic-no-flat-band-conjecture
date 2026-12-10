import PeriodicAcoustic.ConstantIncrementDrift

/-! The local slope bound for the axial adjustment has a constant
uniform over measurable bases with common ellipticity and entry bounds. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- An essential bound on one physical tensor entry bounds its multiplier
on the full mass space. -/
theorem fieldEntryCLM_norm_le_of_ae_bound (A : Field) (hA : BoundedField A) (i j : Fin 3)
    {M : ℝ} (hM : 0 ≤ M) (hEntry : ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) :
    ‖fieldEntryCLM A hA i j‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [fieldEntryCLM_ae A hA i j f,hEntry] with x hx hB
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hB (norm_nonneg _)

private theorem formGraphValue_norm_le_one (k : Phase) : ‖formGraphValue k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖u.1 none‖ ≤ 1*‖u.1‖
  simpa only [one_mul] using PiLp.norm_apply_le u.1 none

private theorem formGraphGrad_norm_le_one (k : Phase) (j : Fin 3) : ‖formGraphGrad k j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖u.1 (some j)‖ ≤ 1*‖u.1‖
  simpa only [one_mul] using PiLp.norm_apply_le u.1 (some j)

private theorem norm_compression_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (X Y : G →L[ℂ] CellL2) (U : CellL2 →L[ℂ] CellL2)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) : ‖X.adjoint.comp (U.comp Y)‖ ≤ ‖U‖ := by
  calc
    _ ≤ ‖X.adjoint‖ * ‖U.comp Y‖ := X.adjoint.opNorm_comp_le _
    _ ≤ ‖X‖ * (‖U‖ * ‖Y‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left (U.opNorm_comp_le Y) (norm_nonneg _)
    _ ≤ 1 * (‖U‖ * 1) := mul_le_mul hX (mul_le_mul_of_nonneg_left hY (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- The background graph operator's norm is bounded by the sum of the nine
physical entry bounds and the norm of the zero-order operator. -/
theorem axialBackgroundOperator_norm_le_of_ae_bound (A : Field) (hA : BoundedField A)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) {M : ℝ} (hM : 0 ≤ M)
    (hBound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M) :
    ‖axialBackgroundOperator A hA W k‖ ≤ 9*M+‖W‖ := by
  let T (i j : Fin 3) := (formGraphGrad k i).adjoint.comp
    ((fieldEntryCLM A hA i j).comp (formGraphGrad k j))
  let U := (formGraphValue k).adjoint.comp (W.comp (formGraphValue k))
  change ‖(∑ i, ∑ j, T i j) + U‖ ≤ 9*M+‖W‖
  refine (norm_add_le (∑ i, ∑ j, T i j) U).trans (add_le_add ?_ ?_)
  · have he (i j : Fin 3) : ‖(formGraphGrad k i).adjoint.comp
        ((fieldEntryCLM A hA i j).comp (formGraphGrad k j))‖ ≤ M :=
      (norm_compression_le _ _ _ (formGraphGrad_norm_le_one k i) (formGraphGrad_norm_le_one k j)).trans
        (fieldEntryCLM_norm_le_of_ae_bound A hA i j hM (hBound i j))
    calc
      ‖∑ i, ∑ j, T i j‖ ≤ ∑ i, ‖∑ j, T i j‖ :=
        norm_sum_le Finset.univ (fun i : Fin 3 => ∑ j, T i j)
      _ ≤ ∑ i : Fin 3, ∑ _ : Fin 3, M := Finset.sum_le_sum fun i _ =>
        (norm_sum_le Finset.univ (T i)).trans (Finset.sum_le_sum fun j _ => he i j)
      _ = 9*M := by
        norm_num
        ring
  · exact norm_compression_le _ _ _ (formGraphValue_norm_le_one k) (formGraphValue_norm_le_one k)

/-- The coefficient in the local drift is independent of the individual
measurable base, its spectrum, the phase and the centre of the comparison. -/
theorem axial_rescaled_local_collision_drift_uniform (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) {a M : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hM : 0 ≤ M) (hBound : ∀ i j, ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M)
    (k : Phase) (j : Fin 3) {r μ δ : ℝ} (hr : 0 < r) (hμ : r ≤ μ) (hδ : 0 < δ)
    (hgap : ∀ n : Index, δ ≤ |momentum k n j^2-μ|) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (r,μ), p.1 ≤ r → Present (affineField (axialStiffnessField j) A p.1) k (p.2-p.1) →
      (δ/(2*max 1 ((9*M+1)/min a 1)))/r*(r-p.1) ≤ μ-p.2 := by
  let I := ContinuousLinearMap.id ℂ CellL2
  let H := axialBackgroundOperator A hA I k
  let c := min a 1
  have hc : 0 < c := lt_min ha zero_lt_one
  have hI : ComplexCoercive I 1 := by
    intro f
    change 1*‖f‖^2 ≤ RCLike.re (inner ℂ f f)
    rw [one_mul,norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hH := axialBackgroundOperator_coercive A hA I hell hI k
  have hHnorm : ‖H‖ ≤ 9*M+1 := (axialBackgroundOperator_norm_le_of_ae_bound A hA I k hM hBound).trans
    (add_le_add_right (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := CellL2)) _)
  have hP : RealElliptic (axialStiffnessField j) 0 := by
    intro x v
    simp only [zero_mul,axialStiffnessField_real_pairing,sq_nonneg]
  have hd := rescaled_local_drift_of_central_lower (axialStiffnessField j) A (axialStiffnessField_bounded j) hA
    (axialStiffnessField_symmetric j) hsym hP ha hell k H rfl hc hH hr hμ hδ
    (fun v hv he => axial_gap_le_rescaled_energy k j hr.le hc H hH hgap v hv (fun w => by
      change inner ℂ ((formGraphEquiv k w).grad j) ((formGraphEquiv k v).grad j) +
        (r : ℂ)*inner ℂ w (H v) = _
      simpa only [weakForm_axialStiffnessField] using he w))
  have hC : 0 < 2*max 1 (‖H‖/c) := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have hC' : 2*max 1 (‖H‖/c) ≤ 2*max 1 ((9*M+1)/c) :=
    mul_le_mul_of_nonneg_left (max_le_max_left _ (div_le_div_of_nonneg_right hHnorm hc.le)) (by norm_num)
  filter_upwards [hd] with p hp hpr hpresent
  have hcoef := div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hδ.le hC hC') hr.le
  exact (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hpr)).trans (hp hpr hpresent)

end PeriodicAcoustic
