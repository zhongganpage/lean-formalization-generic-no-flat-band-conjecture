import PeriodicAcoustic.Class71OpticalFourierSign
import PeriodicAcoustic.Class67SeparatedGraph

/-! In the optical coordinate, a smooth real divergence coefficient
has a bounded opposite-sign quadratic cost on the full weak graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class60 Class66 Class67

attribute [local instance] circleHaarMeasureSpace

private theorem opticalNormalizedAxialPairing_eq
    (T : CellL2 →L[ℂ] CellL2) (a τ : ℝ) (hτ : 0 < τ) (u : formGraph 0) :
    let v := matchedAxialGraphSign a u
    let P := matchedNormalizedGraphMomentum a
    let V := formGraphValue 0
    matchedPhysicalSignedAxialForm a 0 τ T u =
      (inner ℂ (P v) (T (P u))).im/τ +
      (inner ℂ (P v) (T (V u)) + inner ℂ (V v) (T (P u))).re := by
  dsimp only
  rw [matchedPhysicalSignedAxialForm,matchedAxialGraphOperator_pair]
  simp only [zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero,zero_mul,sub_zero,
    Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_add,one_mul]
  rw [add_div,mul_div_cancel_left₀ _ hτ.ne']

private theorem opticalAxialQuadratic_im_bound_finite
    (b : Cell → ℝ) (hb : Continuous b) (a : ℝ)
    (hS : Summable (fun j => oppositeLagWeight 0 j * axialSliceEnvelope b hb j))
    (J : Finset ℤ) (u : formGraph 0) (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    let P := matchedNormalizedGraphMomentum a
    let T := axialProfileMultiplier b hb
    |(inner ℂ (P (matchedAxialGraphSign a u)) (T (P u))).im| ≤
      (3 * oppositeBudget b hb 0)*‖formGraphValue 0 u‖^2 := by
  dsimp only
  let f := formGraphValue 0 u
  let T := axialProfileMultiplier b hb
  let A := inner ℂ (matchedNormalizedGraphMomentum a (matchedAxialGraphSign a u))
    (T (matchedNormalizedGraphMomentum a u))
  let K := oppositeBudget b hb 0
  let F (τ : ℝ) := matchedPhysicalSignedAxialForm a 0 τ T u
  let B := axialMultiplierRows b hb f
  let M := ∑ n ∈ J, ‖axialL2Projection n f‖^2
  have h (τ : ℝ) (hτ : 0 < τ) : |F τ - separatedPairing a J B| ≤ (K/τ)*M := by
    rw [show F τ = matchedPhysicalSignedAxialForm a 0 τ T u from rfl,
      matchedPhysicalSignedAxialForm_eq_finite a 0 τ hτ.ne' T
        (Class39.axialProfileMultiplier_isSelfAdjoint b hb) J u hu]
    apply abs_matchedPairing_sub_separated_le a 0 τ hτ J B
      (fun n => ‖axialL2Projection n f‖) (axialSliceEnvelope b hb) (axialSliceEnvelope_nonneg b hb) hS
    intro n m
    exact axialProfileMultiplier_inner_le_axialSliceSup b hb
      (by simpa only [one_smul] using smul_axialL2Projection_support f n (1 : ℂ))
      (by simpa only [one_smul] using smul_axialL2Projection_support f m (1 : ℂ))
  have hD : A.im = 2*(F 1-F 2) := by
    have h1 := opticalNormalizedAxialPairing_eq T a 1 (by norm_num) u
    have h2 := opticalNormalizedAxialPairing_eq T a 2 (by norm_num) u
    change A.im = 2*(matchedPhysicalSignedAxialForm a 0 1 T u -
      matchedPhysicalSignedAxialForm a 0 2 T u)
    dsimp only at h1 h2
    rw [h1,h2]
    change A.im = 2*(A.im/1+_-(A.im/2+_))
    ring
  have hM : M ≤ ‖f‖^2 := by
    rw [← (axialL2Projection_norm_hasSum f).tsum_eq]
    exact (axialL2Projection_norm_hasSum f).summable.sum_le_tsum J (fun _ _ => sq_nonneg _)
  have h1 := h 1 zero_lt_one
  have h2 := h 2 (by norm_num)
  change |A.im| ≤ (3*K)*‖f‖^2
  calc
    _ = 2*|(F 1 - separatedPairing a J B) - (F 2 - separatedPairing a J B)| := by
      rw [hD,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring
    _ ≤ 2*(|F 1 - separatedPairing a J B|+|F 2 - separatedPairing a J B|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ 2*((K/1)*M+(K/2)*M) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
    _ = (3*K)*M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) (oppositeBudget_nonneg b hb 0))

private theorem opticalAxialMomentum_eq_scaled (u : formGraph 0) :
    opticalAxialMomentum u =
      ((2*Real.pi : ℝ) : ℂ) • matchedNormalizedGraphMomentum (1/2) u := by
  let R : ℂ := ((2*Real.pi : ℝ) : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hPi : R * ((1/2 : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by ring)
  simp only [opticalAxialMomentum,matchedNormalizedGraphMomentum,add_apply,smul_apply,smul_add,smul_smul]
  change _ = (R*R⁻¹) • formGraphGrad 0 0 u + (R*((1/2:ℝ):ℂ)) • formGraphValue 0 u
  rw [mul_inv_cancel₀ hR,one_smul,hPi]

private theorem opticalAxialProfileMultiplier_eq (b : C(Cell,ℝ)) :
    axialProfileMultiplier b b.continuous = realProfileMul b := by
  ext u : 1
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (fun x _ _ => b x)
    (continuous_boundedField (fun _ _ => b.continuous)) 0 0 u,realProfileMul_ae b u]
    with x h1 h2
  exact h1.trans h2.symm

theorem opticalAxialQuadratic_fourierSign_im_bound
    (b : C(Cell,ℝ))
    (hS : Summable (fun j => oppositeLagWeight 0 j * axialSliceEnvelope b b.continuous j))
    (u : formGraph 0) :
    |(inner ℂ (opticalAxialMomentum (matchedAxialGraphSign (1/2) u))
      (realProfileMul b (opticalAxialMomentum u))).im| ≤
      ((2*Real.pi)^2*(3*oppositeBudget b b.continuous 0))*‖formGraphValue 0 u‖^2 := by
  let P := matchedNormalizedGraphMomentum (1/2)
  let V := formGraphValue 0
  let T := axialProfileMultiplier b b.continuous
  let K := 3*oppositeBudget b b.continuous 0
  have hP :
      |(inner ℂ (P (matchedAxialGraphSign (1/2) u)) (T (P u))).im| ≤ K*‖V u‖^2 := by
    apply le_of_axialBandGraphProjection_le u
      ((Complex.continuous_im.comp ((P.continuous.comp
        (matchedAxialGraphSign_isometry (1/2)).continuous).inner
        (T.continuous.comp P.continuous))).abs).continuousAt
      (continuous_const.mul (V.continuous.norm.pow 2)).continuousAt
    intro N
    apply opticalAxialQuadratic_im_bound_finite b b.continuous (1/2) hS (Finset.Icc (-(N : ℤ)) N)
    intro n hn
    rw [axialBandGraphProjection_value_coeff,ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]
  rw [opticalAxialMomentum_eq_scaled,opticalAxialMomentum_eq_scaled,← opticalAxialProfileMultiplier_eq,
    map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    abs_mul,abs_of_nonneg (mul_self_nonneg (2*Real.pi))]
  rw [← pow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left hP (sq_nonneg _)

private theorem opticalRealAxialIterate_continuous (b : Cell → ℝ)
    (hb : SmoothPeriodicScalar (fun x => (b x : ℂ))) (k : ℕ) :
    Continuous ((realCoordinateDeriv 0)^[k] b) := by
  have hs : SmoothPeriodicScalar (fun x => (((realCoordinateDeriv 0)^[k] b) x : ℂ)) := by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [Function.iterate_succ_apply',← coordinateDeriv_ofReal _ ih 0]
      exact ih.coordinateDerivative 0
  exact Complex.continuous_re.comp hs.continuous

theorem exists_opticalAxialQuadratic_fourierSign_im_bound_smooth
    (b : C(Cell,ℝ)) (hb : SmoothPeriodicScalar (realComplexProfile b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : formGraph 0,
      |(inner ℂ (opticalAxialMomentum (matchedAxialGraphSign (1/2) u))
        (realProfileMul b (opticalAxialMomentum u))).im| ≤ C*‖formGraphValue 0 u‖^2 := by
  obtain ⟨D₀,hD₀,h₀⟩ := (isCompact_range b.continuous).isBounded.exists_pos_norm_le
  obtain ⟨D₄,hD₄,h₄⟩ :=
    (isCompact_range (opticalRealAxialIterate_continuous b hb 4)).isBounded.exists_pos_norm_le
  let D := max D₀ D₄
  obtain ⟨_,_,h⟩ := exists_oppositeBudget_of_smooth 1 zero_lt_one
  have hS₁ := (h b hb b.continuous D (hD₀.le.trans (le_max_left _ _))
    (fun x => by
      simpa only [Real.norm_eq_abs] using (h₀ (b x) ⟨x,rfl⟩).trans (le_max_left _ D₄))
    (fun x => by
      simpa only [Real.norm_eq_abs] using
        (h₄ (((realCoordinateDeriv 0)^[4] b) x) ⟨x,rfl⟩).trans (le_max_right D₀ _))).1
  have hS : Summable (fun j => oppositeLagWeight 0 j * axialSliceEnvelope b b.continuous j) :=
    hS₁.of_nonneg_of_le
      (fun j => mul_nonneg (oppositeLagWeight_nonneg 0 j) (axialSliceEnvelope_nonneg b b.continuous j))
      (fun j => mul_le_mul_of_nonneg_right
        (by simp [oppositeLagWeight]) (axialSliceEnvelope_nonneg b b.continuous j))
  exact ⟨(2*Real.pi)^2*(3*oppositeBudget b b.continuous 0),
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (oppositeBudget_nonneg b b.continuous 0)),
    opticalAxialQuadratic_fourierSign_im_bound b hS⟩

end PeriodicAcoustic.Class71

