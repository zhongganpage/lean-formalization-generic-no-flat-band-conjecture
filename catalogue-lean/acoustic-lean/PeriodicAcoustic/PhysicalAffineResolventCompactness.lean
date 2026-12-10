import PeriodicAcoustic.AffineRellichInputs
import PeriodicAcoustic.AffineResolventCompactness

/-! Real-part ellipticity controls the physical affine resolvents on
complex parameter sets, uniformly over the base coefficients. -/

noncomputable section

open Set UnitAddTorus
open scoped InnerProductSpace BigOperators ComplexConjugate BoundedContinuousFunction

namespace PeriodicAcoustic

/-- At fixed real phase the slope of the complex graph pencil is the
zero-energy pencil of the increment. -/
theorem complexAffineGraphPencil_eq_affine (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (E : ℝ) (k : Phase) (z : ℂ) :
    complexAffineGraphPencil A B hA hB E k z = formPencil A hA E k + z • formPencil B hB 0 k := by
  unfold complexAffineGraphPencil formPencil
  simp only [Complex.ofReal_zero,zero_smul,sub_zero,ContinuousLinearMap.comp_add,ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,Finset.sum_add_distrib,Finset.smul_sum]
  abel

/-- A positive ellipticity floor for the real part gives a coercivity
constant independent of the imaginary scale and of the base coefficients. -/
theorem complexAffineGraphPencil_reference_coercive (A B : Field) (hA : BoundedField A) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (k : Phase) (z : ℂ) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic (affineField A B z.re) a) :
    ComplexCoercive (complexAffineGraphPencil A B hA hB (-1) k z)
      (min a 1/(‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2) := by
  let F := affineField A B z.re
  let hF := affineField_bounded A B hA hB z.re
  let S := formGraphShift 0 k
  let C := ‖(formGraphShift k 0).toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  intro x
  let u := formGraphEquiv k (S x)
  have hBu : (inner ℂ x (formPencil B hB 0 k x)).im = 0 := by
    have he := inner_formPencil_physical B hB 0 k x x
    simp only [Complex.ofReal_zero,zero_mul,sub_zero] at he
    rw [he]
    have hs := Inertia.weakForm_conjugate hBs u u
    have hi := congrArg Complex.im hs
    simp only [Complex.conj_im] at hi
    linarith only [hi]
  have heq : (inner ℂ x (complexAffineGraphPencil A B hA hB (-1) k z x)).re =
      (inner ℂ x (formPencil F hF (-1) k x)).re := by
    rw [show formPencil F hF (-1) k = complexAffineGraphPencil A B hA hB (-1) k (z.re : ℂ) from
      (complexAffineGraphPencil_real A B hA hB (-1) k z.re).symm,complexAffineGraphPencil_eq_affine,
      complexAffineGraphPencil_eq_affine]
    simp only [add_apply,smul_apply,inner_add_right,Complex.add_re]
    rw [inner_smul_right x _ z,inner_smul_right x _ (z.re : ℂ)]
    simp only [Complex.mul_re,hBu,mul_zero,sub_zero,Complex.ofReal_re]
  have hnorm : ‖x‖ ≤ C*‖S x‖ := by
    have h := (formGraphShift k 0).toContinuousLinearMap.le_opNorm (S x)
    change ‖(formGraphShift k 0) (S x)‖ ≤ ‖(formGraphShift k 0).toContinuousLinearMap‖ * ‖S x‖ at h
    have hi : (formGraphShift k 0) (S x) = x := (formGraphShift 0 k).symm_apply_apply x
    rw [hi] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hnorm₂ : ‖x‖^2/C^2 ≤ ‖S x‖^2 := (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by
    have h := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
    rwa [mul_pow,mul_comm (C^2)] at h)
  rw [heq,inner_formPencil_physical F hF,Complex.sub_re,Complex.re_ofReal_mul]
  simp only [neg_mul,sub_neg_eq_add,one_mul]
  have hfloor := weakForm_floor hF hell u
  have hn := formGraph_kinetic_norm k (S x)
  have hK : 0 ≤ kinetic k (mFourierCoeff u.val) :=
    tsum_nonneg fun i => mul_nonneg (modeWeight_nonneg k i) (sq_nonneg _)
  have hm : (inner ℂ (formGraphValue 0 x) (formGraphValue 0 x)).re = ‖u.val‖^2 := by
    have hv : u.val = formGraphValue 0 x := formGraphValue_shift 0 k x
    rw [hv]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hm]
  change min a 1/C^2 * ‖x‖^2 ≤ (weakForm F u u).re + ‖u.val‖^2
  calc
    _ = min a 1*(‖x‖^2/C^2) := by ring
    _ ≤ min a 1*‖S x‖^2 := mul_le_mul_of_nonneg_left hnorm₂ (le_min ha.le zero_le_one)
    _ ≤ _ := by
      change ‖S x‖^2 = ‖u.val‖^2 + kinetic k (mFourierCoeff u.val) at hn
      rw [hn,mul_add]
      linarith only [hfloor,mul_le_mul_of_nonneg_right (min_le_left a 1) hK,
        mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg ‖u.val‖)]

/-- The actual complex graph inverse is uniformly bounded wherever the
real part of the principal tensor has a common ellipticity floor. -/
theorem complexAffineGraphPencil_inverse_norm_bound (A B : Field) (hA : BoundedField A)
    (hB : BoundedField B) (hBs : ∀ x i j, B x i j = B x j i) (k : Phase) (z : ℂ)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic (affineField A B z.re) a) :
    IsUnit (complexAffineGraphPencil A B hA hB (-1) k z) ∧
      ‖Ring.inverse (complexAffineGraphPencil A B hA hB (-1) k z)‖ ≤
        (min a 1/(‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2)⁻¹ := by
  have hcoer := complexAffineGraphPencil_reference_coercive A B hA hB hBs k z ha hell
  have hc : 0 < min a 1/(‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2 := by positivity
  let T := hcoer.equiv hc
  have hT : (T : formGraph 0 →L[ℂ] formGraph 0) = complexAffineGraphPencil A B hA hB (-1) k z := rfl
  refine ⟨⟨T.toUnit,hT⟩,?_⟩
  rw [← hT, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  exact hcoer.norm_inverse_le hc

set_option maxHeartbeats 600000 in
/-- For fixed increment and real phase, all complex reference-resolvent
curves with a common real-part ellipticity floor have compact closure
on every compact parameter set in the uniform operator norm. -/
theorem isCompact_closure_physical_affine_resolvent_curves (B : Field) (hB : BoundedField B)
    (hBs : ∀ x i j, B x i j = B x j i) (k : Phase) {S : Set ℂ} (hS : IsCompact S)
    {a : ℝ} (ha : 0 < a) :
    IsCompact (closure {f : S →ᵇ (CellL2 →L[ℂ] CellL2) | ∃ (A : Field) (hA : BoundedField A),
      ∀ z : S, RealElliptic (affineField A B (z : ℂ).re) a ∧
        f z = complexAffineResolvent A B hA hB k (z : ℂ)}) := by
  let M := (min a 1/(‖(formGraphShift k 0).toContinuousLinearMap‖+1)^2)⁻¹
  have hM : 0 ≤ M := by dsimp [M]; positivity
  apply (isCompact_closure_affine_sandwich_curves (formGraphValue 0) isCompactOperator_formGraphValue hS M
    ‖formPencil B hB 0 k‖ hM (norm_nonneg (formPencil B hB 0 k))).of_isClosed_subset isClosed_closure
  apply closure_mono
  rintro f ⟨A,hA,hf⟩
  refine ⟨formPencil A hA (-1) k,formPencil B hB 0 k,le_rfl,fun z => ?_⟩
  obtain ⟨hz,hNz⟩ := complexAffineGraphPencil_inverse_norm_bound A B hA hB hBs k (z : ℂ) ha (hf z).1
  rw [← complexAffineGraphPencil_eq_affine]
  exact ⟨hz,hNz,(hf z).2⟩

end PeriodicAcoustic
