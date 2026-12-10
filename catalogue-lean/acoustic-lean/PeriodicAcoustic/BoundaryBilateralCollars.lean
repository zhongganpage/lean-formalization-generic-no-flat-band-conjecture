import PeriodicAcoustic.BoundaryBilateralGauge

/-! A nonzero same-side correction satisfying both directional bounds. -/

noncomputable section

open scoped InnerProductSpace ENNReal

namespace PeriodicAcoustic.BoundaryBilateral

def collarProjection : Seq →L[ℂ] Seq :=
  InnerProductSpace.rankOne ℂ (coordinate 0) (coordinate 0)

theorem collarProjection_apply (x : Seq) (n : ℤ) :
    collarProjection x n = if n = 0 then x 0 else 0 := by
  rw [collarProjection, InnerProductSpace.rankOne_apply]
  simp only [coordinate, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul, mul_one,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply, mul_ite, mul_zero]

theorem collarProjection_norm (x : Seq) : ‖collarProjection x‖ = ‖x 0‖ := by
  rw [collarProjection, InnerProductSpace.rankOne_apply, norm_smul]
  have h : inner ℂ (coordinate 0) x = x 0 := by simp [coordinate, lp.inner_single_left]
  rw [h]
  simp [coordinate, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]

theorem collarProjection_compact : IsCompactOperator collarProjection := by
  have h := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  exact (h.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight (coordinate 0))).comp_clm
    (innerSL ℂ (coordinate 0))

theorem collarProjection_ne_zero : collarProjection ≠ 0 := by
  intro h
  have h0 := congrArg (fun T : Seq →L[ℂ] Seq => T (coordinate 0) 0) h
  simp [collarProjection_apply, coordinate] at h0

def collarLeft : Seq →L[ℂ] Seq := collarProjection

def collarRight : Seq →L[ℂ] Seq := (2 : ℂ) • collarProjection

theorem collarCorrections_properties : collarLeft ≠ 0 ∧ collarRight ≠ 0 ∧
    IsCompactOperator collarLeft ∧ IsCompactOperator collarRight :=
  ⟨collarProjection_ne_zero, smul_ne_zero (by norm_num) collarProjection_ne_zero,
    collarProjection_compact, by
      change IsCompactOperator ((2 : ℂ) • (collarProjection : Seq → Seq))
      exact collarProjection_compact.smul (2 : ℂ)⟩

def collarStretch : Seq →L[ℂ] Seq := 1 + collarProjection

def collarUnstretch : Seq →L[ℂ] Seq := 1 - (1 / 2 : ℂ) • collarProjection

def collarScale (n : ℤ) : ℝ := if n = 0 then 2 else 1

theorem collarScale_pos (n : ℤ) : 0 < collarScale n := by
  unfold collarScale
  split <;> norm_num

theorem collarScale_bounds (n : ℤ) : 1 ≤ collarScale n ∧ collarScale n ≤ 2 := by
  unfold collarScale
  split <;> norm_num

theorem collarStretch_apply (x : Seq) (n : ℤ) :
    collarStretch x n = (collarScale n : ℂ) * x n := by
  simp only [collarStretch, add_apply, one_apply_eq_self, lp.coeFn_add, Pi.add_apply,
    collarProjection_apply, collarScale]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · simp

theorem collarUnstretch_apply (x : Seq) (n : ℤ) :
    collarUnstretch x n = ((collarScale n)⁻¹ : ℝ) * x n := by
  simp only [collarUnstretch, sub_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply,
    smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, collarProjection_apply, collarScale]
  split_ifs with h
  · rw [h, Complex.ofReal_inv]
    norm_num
    ring
  · simp

theorem collarStretch_unstretch (x : Seq) : collarStretch (collarUnstretch x) = x := by
  apply lp.ext
  funext n
  rw [collarStretch_apply, collarUnstretch_apply, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (collarScale_pos n).ne'), one_mul]

theorem collarUnstretch_stretch (x : Seq) : collarUnstretch (collarStretch x) = x := by
  apply lp.ext
  funext n
  rw [collarUnstretch_apply, collarStretch_apply, Complex.ofReal_inv, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (collarScale_pos n).ne'), one_mul]

theorem collarStretch_adjoint : collarStretch.adjoint = collarStretch := by
  simp [collarStretch, collarProjection, ContinuousLinearMap.adjoint_one]

theorem collarStretch_square : collarStretch.comp collarStretch = 1 + collarLeft + collarRight := by
  ext x n
  simp only [ContinuousLinearMap.comp_apply, collarStretch_apply, add_apply, one_apply_eq_self,
    lp.coeFn_add, Pi.add_apply, collarLeft, collarRight, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, collarProjection_apply, collarScale]
  split_ifs with h
  · rw [h]
    push_cast
    ring
  · simp

def collaredTransfer (T : Seq →L[ℂ] Seq) : Seq →L[ℂ] Seq :=
  collarStretch.comp (T.comp collarStretch)

theorem collaredTransfer_adjoint (T : Seq →L[ℂ] Seq) :
    (collaredTransfer T).adjoint = collaredTransfer T.adjoint := by
  simp only [collaredTransfer, ContinuousLinearMap.adjoint_comp, collarStretch_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem collaredTransfer_injective (T : Seq →L[ℂ] Seq) (hT : Function.Injective T) :
    Function.Injective (collaredTransfer T) := by
  have hS : Function.Injective collarStretch := Function.LeftInverse.injective collarUnstretch_stretch
  exact hS.comp (hT.comp hS)

theorem collaredTransfer_denseRange (T : Seq →L[ℂ] Seq) (hT : DenseRange T) :
    DenseRange (collaredTransfer T) := by
  have hS : Function.Surjective collarStretch := Function.RightInverse.surjective collarStretch_unstretch
  exact hS.denseRange.comp (hT.comp hS.denseRange T.continuous) collarStretch.continuous

theorem collaredTransfer_compact (T : Seq →L[ℂ] Seq) (hT : IsCompactOperator T) :
    IsCompactOperator (collaredTransfer T) :=
  (hT.comp_clm collarStretch).clm_comp collarStretch

/-- The two corrections are independent of the Laurent parameter. -/
def collaredPencil (T : Seq →L[ℂ] Seq) (z : ℂ) : Seq →L[ℂ] Seq :=
  1 + collarLeft + collarRight + z • collaredTransfer T + z⁻¹ • (collaredTransfer T).adjoint

theorem collaredPencil_congruent (T : Seq →L[ℂ] Seq) (z : ℂ) :
    collaredPencil T z = collarStretch.comp ((pencil T z).comp collarStretch) := by
  unfold collaredPencil
  rw [collaredTransfer_adjoint]
  have h1 : (1 : Seq →L[ℂ] Seq).comp collarStretch = collarStretch :=
    ContinuousLinearMap.id_comp _
  simp only [pencil, collaredTransfer,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.smul_comp, h1, collarStretch_square]

theorem collaredPencil_nonzero_kernel (T : Seq →L[ℂ] Seq) (z : ℂ) (x : Seq)
    (hx : x ≠ 0) (hKernel : pencil T z x = 0) :
    collarUnstretch x ≠ 0 ∧ collaredPencil T z (collarUnstretch x) = 0 := by
  constructor
  · intro h
    have h' := congrArg collarStretch h
    exact hx (by simpa only [collarStretch_unstretch, map_zero] using h')
  · rw [collaredPencil_congruent, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      collarStretch_unstretch, hKernel, map_zero]

theorem collaredTransfer_coordinate (T : Seq →L[ℂ] Seq) (w : ℤ → ℝ)
    (hT : ∀ x n, T x n = (w (n - 1) : ℂ) * x (n - 1)) (x : Seq) (n : ℤ) :
    collaredTransfer T x n = ((collarScale n * w (n - 1) * collarScale (n - 1) : ℝ) : ℂ) * x (n - 1) := by
  rw [collaredTransfer, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    collarStretch_apply, hT, collarStretch_apply, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private theorem adjoint_coordinates (T : Seq →L[ℂ] Seq) (w : ℤ → ℝ)
    (hT : ∀ x n, T x n = (w (n - 1) : ℂ) * x (n - 1)) (x : Seq) (n : ℤ) :
    T.adjoint x n = (w n : ℂ) * x (n + 1) := by
  have hBasis : T (coordinate n) = (w n : ℂ) • coordinate (n + 1) := by
    apply lp.ext
    funext j
    rw [hT]
    have hEq : j - 1 = n ↔ j = n + 1 := by omega
    simp only [coordinate, lp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : j - 1 = n
    · simp [hEq.mp h]
    · simp [h, mt hEq.mpr h]
  have hCoord (v : Seq) (j : ℤ) : inner ℂ (coordinate j) v = v j := by
    simp [coordinate, lp.inner_single_left]
  rw [← hCoord (T.adjoint x) n, T.adjoint_inner_right, hBasis, inner_smul_left, Complex.conj_ofReal,
    hCoord]

private theorem projection_directional_bound (T : Seq →L[ℂ] Seq) (n : ℤ) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, T x n = (c : ℂ) * x 0) (x : Seq) :
    ‖collarProjection x‖ ≤ (Real.sqrt c)⁻¹ * Real.sqrt ‖T x‖ * Real.sqrt ‖x‖ := by
  have hT' := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (T x) n
  rw [hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc] at hT'
  have hX := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x 0
  have hS : (‖x 0‖ * ‖x 0‖) ≤ (‖T x‖ / c) * ‖x‖ :=
    mul_le_mul ((le_div_iff₀ hc).mpr (by rwa [mul_comm])) hX (norm_nonneg _) (by positivity)
  rw [collarProjection_norm]
  calc
    ‖x 0‖ = Real.sqrt (‖x 0‖ * ‖x 0‖) := by rw [← pow_two, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt ((‖T x‖ / c) * ‖x‖) := Real.sqrt_le_sqrt hS
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_div (norm_nonneg _), div_eq_mul_inv,
      mul_comm (Real.sqrt ‖T x‖)]

/-- Both nonzero corrections have the required directional bound with
exponent `1/2`. -/
theorem collaredTransfer_directional_bounds (T : Seq →L[ℂ] Seq) (w : ℤ → ℝ)
    (hT : ∀ x n, T x n = (w (n - 1) : ℂ) * x (n - 1))
    (hL : 0 < w (-1)) (hR : 0 < w 0) : ∃ C_L C_R : ℝ, 0 < C_L ∧ 0 < C_R ∧
      (∀ x, ‖collarLeft x‖ ≤ C_L * Real.sqrt ‖(collaredTransfer T).adjoint x‖ * Real.sqrt ‖x‖) ∧
      ∀ x, ‖collarRight x‖ ≤ C_R * Real.sqrt ‖collaredTransfer T x‖ * Real.sqrt ‖x‖ := by
  let v (n : ℤ) := collarScale (n + 1) * w n * collarScale n
  have hv (x : Seq) (n : ℤ) : collaredTransfer T x n = (v (n - 1) : ℂ) * x (n - 1) := by
    simpa only [v, sub_add_cancel] using collaredTransfer_coordinate T w hT x n
  have hleft (x : Seq) : (collaredTransfer T).adjoint x (-1) = ((2 * w (-1) : ℝ) : ℂ) * x 0 := by
    simpa [v, collarScale, mul_comm] using adjoint_coordinates _ v hv x (-1)
  have hright (x : Seq) : collaredTransfer T x 1 = ((2 * w 0 : ℝ) : ℂ) * x 0 := by
    simpa [v, collarScale, mul_comm] using hv x 1
  let l := (Real.sqrt (2 * w (-1)))⁻¹
  let r := (Real.sqrt (2 * w 0))⁻¹
  have hl : 0 < l := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  refine ⟨l, 2 * r, hl, by positivity, fun x => ?_, fun x => ?_⟩
  · exact projection_directional_bound _ (-1) (by positivity) hleft x
  · have h := projection_directional_bound (collaredTransfer T) 1 (by positivity) hright x
    change ‖(2 : ℂ) • collarProjection x‖ ≤ _
    rw [norm_smul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    simpa only [mul_assoc, r] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

end PeriodicAcoustic.BoundaryBilateral
