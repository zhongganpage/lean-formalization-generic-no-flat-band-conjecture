import PeriodicAcoustic.Class37PhysicalOuterSign
import PeriodicAcoustic.Class37OuterAxialWeights

/-! The finite-axial-window proof of the one-sign lower bound. Angular
Fourier support is unrestricted throughout. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

private theorem l2_ext_of_modes {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem sum_axial_components_of_support (J : Finset ℤ) {f : CellL2}
    (hf : AxialL2SupportedOn (J : Set ℤ) f) : (∑ r ∈ J, axialL2Projection r f) = f := by
  apply l2_ext_of_modes
  intro n
  rw [← coefficientCLM_apply n]
  simp only [map_sum,coefficientCLM_apply,axialL2Projection_coeff]
  by_cases hn : n 0 ∈ J
  · rw [Finset.sum_eq_single_of_mem (n 0) hn]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [hf n hn]
    refine Finset.sum_eq_zero fun r hr => ?_
    have he : n 0 ≠ r := fun h => hn (h.symm ▸ hr)
    simp [he]

private theorem axial_first_grad_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphGrad 0 0 u) n =
      (axialLabelMomentum (n 0) : ℂ)*mFourierCoeff (formGraphValue 0 u) n := by
  have h := (mem_formGraph 0 _).mp u.property 0 n
  change mFourierCoeff (formGraphGrad 0 0 u) n = (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n at h
  simpa [momentum,axialLabelMomentum] using h

private theorem axial_grad_eq_sum_components (J : Finset ℤ) {u : formGraph 0}
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    formGraphGrad 0 0 u = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  have hg : AxialL2SupportedOn (J : Set ℤ) (formGraphGrad 0 0 u) := by
    intro n hn
    rw [axial_first_grad_coeff,hu n hn,mul_zero]
  rw [← sum_axial_components_of_support J hg]
  apply Finset.sum_congr rfl
  intro r _
  have h := axialProjection_first_grad 0 r u
  rw [axialProjection_grad,axialProjection_value] at h
  simpa [axialLabelMomentum] using h

private theorem axialComponent_support (f : CellL2) (r : ℤ) (z : ℂ) :
    AxialL2SupportedOn ({r} : Set ℤ) (z • axialL2Projection r f) := by
  intro n hn
  have hn' : n 0 ≠ r := fun h => hn (Set.mem_singleton_iff.mpr h)
  rw [← coefficientCLM_apply,map_smul,coefficientCLM_apply,axialL2Projection_coeff,
    ite_eq_right hn',smul_zero]

/-- The weighted axial partial sum has the squared physical norm given
by the corresponding weighted sum of its orthogonal axial components. -/
private theorem norm_sq_weighted_axial_sum (J : Finset ℤ) (z : ℤ → ℂ) (f : CellL2) :
    ‖∑ r ∈ J, z r • axialL2Projection r f‖^2 = ∑ r ∈ J, ‖z r • axialL2Projection r f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single_of_mem r hr,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner (𝕜 := ℂ)]
  intro m _ hmr
  have hd : Disjoint ({r} : Set ℤ) ({m} : Set ℤ) := by
    simpa only [Set.disjoint_singleton_left,Set.mem_singleton_iff] using Ne.symm hmr
  rw [inner_eq_zero_of_disjoint_axialSupport hd (axialComponent_support f r (z r))
    (axialComponent_support f m (z m)),Complex.zero_re]

/-- A pointwise axial floor gives the same floor on the physical mass pairing. -/
theorem axialProfileMultiplier_re_lower (α : Cell → ℝ) (hα : Continuous α)
    {a : ℝ} (ha : ∀ x, a ≤ α x) (f : CellL2) :
    a * ‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re := by
  let hp := continuous_boundedPotential hα
  have he : axialProfileMultiplier α hα f = potentialOperator α hp f := by
    apply Lp.ext
    filter_upwards [fieldEntryCLM_ae (fun x _ _ => α x) (continuous_boundedField (fun _ _ => hα)) 0 0 f,
      potentialOperator_ae α hp f] with x h₁ h₂
    exact h₁.trans h₂.symm
  rw [he]
  let hconst := continuous_boundedPotential (continuous_const : Continuous fun _ : Cell => a)
  rw [(potentialOperator_re_eq_weighted_integral α hp f).2,← mass_eq_norm,mass_fourierCoeff,← integral_const_mul]
  exact integral_mono_ae (potentialOperator_re_eq_weighted_integral _ hconst f).1
    (potentialOperator_re_eq_weighted_integral α hp f).1
    (Filter.Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (ha x) (sq_nonneg _))

private theorem axialLabel_abs_ge {N : ℕ} {r : ℤ} (hr : N+1 ≤ r.natAbs) :
    2*Real.pi*((N : ℝ)+1) ≤ |axialLabelMomentum r| := by
  have h := (Nat.cast_le (α := ℝ)).mpr hr
  have h' : (N : ℝ)+1 ≤ |(r : ℝ)| := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using h
  rw [axialLabelMomentum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

private theorem axialGeometricWeight_eq_sqrt_momentum (r q : ℤ) :
    axialGeometricWeight r q = Real.sqrt |axialLabelMomentum r| * Real.sqrt |axialLabelMomentum q| := by
  rw [axialGeometricWeight,abs_mul,Real.sqrt_mul (abs_nonneg _)]

private theorem axialGeometricWeight_pos {r q : ℤ}
    (hr : 0 < |axialLabelMomentum r|) (hq : 0 < |axialLabelMomentum q|) : 0 < axialGeometricWeight r q := by
  rw [axialGeometricWeight_eq_sqrt_momentum]
  exact mul_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hq)

def finiteAxialWeightError (M N : ℕ) : ℝ := (2*(M : ℝ)+1)*(M : ℝ)^2 / (4*((N : ℝ)+1)^2)

private theorem finiteAxialWeightError_nonneg (M N : ℕ) : 0 ≤ finiteAxialWeightError M N := by
  unfold finiteAxialWeightError
  positivity

/-- On a finite set of one-sign outer axial labels, the signed physical
anticommutator is bounded below in L² by the normalized row-error budget.
The constants do not depend on the number of retained axial labels. -/
theorem finite_axial_anticommutator_lower {α : Cell → ℝ} (hα : Continuous α)
    {a : ℝ} (ha : ∀ x, a ≤ α x) {M N : ℕ} (hdegree : AxialProfileDegree M α)
    (σ : ℝ) (J : Finset ℤ) (houter : ∀ r ∈ J, N+1 ≤ r.natAbs)
    (hsign : ∀ r ∈ J, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    (hbudget : 0 ≤ 2*a - ‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)
    {u : formGraph 0} (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    (2*a-‖axialProfileMultiplier α hα‖*finiteAxialWeightError M N)*(2*Real.pi*((N : ℝ)+1))*
      ‖formGraphValue 0 u‖^2 ≤
      σ*((inner ℂ (formGraphGrad 0 0 u) (axialProfileMultiplier α hα (formGraphValue 0 u))).re +
        (inner ℂ (formGraphValue 0 u) (axialProfileMultiplier α hα (formGraphGrad 0 0 u))).re) := by
  let T := axialProfileMultiplier α hα
  let f := formGraphValue 0 u
  let p (r : ℤ) := |axialLabelMomentum r|
  let X (r : ℤ) := axialL2Projection r f
  let w (r : ℤ) := (Real.sqrt (p r) : ℂ) • X r
  let W : CellL2 := ∑ r ∈ J, w r
  let μ : ℝ := ∑ r ∈ J, ‖w r‖^2
  let D : ℝ := (M : ℝ)^2 / (4*((N : ℝ)+1)^2)
  let R (r m : ℤ) := axialNormalizedSameSignWeight r m-2
  let C (r m : ℤ) := (inner ℂ (w r) (T (w m))).re
  let Err : ℝ := ∑ r ∈ J, ∑ m ∈ J, R r m*C r m
  have hp (r : ℤ) (hr : r ∈ J) : 0 < p r := by
    exact (show 0 < 2*Real.pi*((N : ℝ)+1) by positivity).trans_le (axialLabel_abs_ge (houter r hr))
  have hW : ‖W‖^2 = μ := norm_sq_weighted_axial_sum J (fun r => (Real.sqrt (p r) : ℂ)) f
  have hf : f = ∑ r ∈ J, X r := (sum_axial_components_of_support J hu).symm
  have hDf := axial_grad_eq_sum_components J hu
  have hμ : (2*Real.pi*((N : ℝ)+1))*‖f‖^2 ≤ μ := by
    conv_lhs => rw [hf]
    rw [show ‖∑ r ∈ J, X r‖^2 = ∑ r ∈ J, ‖X r‖^2 from by
      simpa only [one_smul] using norm_sq_weighted_axial_sum J (fun _ => (1 : ℂ)) f,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    have hν := axialLabel_abs_ge (houter r hr)
    simp only [w,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt (hp r hr).le]
    exact mul_le_mul_of_nonneg_right hν (sq_nonneg _)
  have hC (r m : ℤ) : C r m = axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re := by
    rw [axialGeometricWeight_eq_sqrt_momentum]
    simp only [C,w,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,p]
    ring
  have hErrRows : |Err| ≤ ‖T‖*finiteAxialWeightError M N*μ := by
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hrow (r m : ℤ) (hr : r ∈ J) (hm : m ∈ J) : |R r m*C r m| ≤
        D*‖T‖*(if (r-m).natAbs ≤ M then ‖w r‖*‖w m‖ else 0) := by
      by_cases hhop : (r-m).natAbs ≤ M
      · have hCast : |(r : ℝ)-(m : ℝ)| ≤ (M : ℝ) := by
          have hI : |r-m| ≤ (M : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hhop
          exact_mod_cast hI
        have hWgt := axialNormalizedSameSignWeight_sub_two_bounds (houter r hr) (houter m hm)
        have hdef : |R r m| ≤ D := by
          rw [abs_of_nonneg hWgt.1]
          apply hWgt.2.trans
          exact div_le_div_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mpr hCast) (by positivity)
        have hInner : |C r m| ≤ ‖T‖*(‖w r‖*‖w m‖) := by
          change |(inner ℂ (w r) (T (w m))).re| ≤ _
          calc
            _ ≤ ‖inner ℂ (w r) (T (w m))‖ := Complex.abs_re_le_norm _
            _ ≤ ‖w r‖*‖T (w m)‖ := norm_inner_le_norm _ _
            _ ≤ ‖w r‖*(‖T‖*‖w m‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
            _ = _ := by ring
        rw [abs_mul,ite_eq_left hhop]
        exact (mul_le_mul hdef hInner (abs_nonneg _) hD).trans_eq (by ring)
      · have he : (M : ℤ) < |r-m| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (lt_of_not_ge hhop)
        have hzero : inner ℂ (w r) (T (w m)) = 0 :=
          axialProfileMultiplier_inner_eq_zero_of_separated_support hα hdegree
            (axialComponent_support f r _) (axialComponent_support f m _)
            (fun i hi j hj => by simpa only [(Set.mem_singleton_iff.mp hi),(Set.mem_singleton_iff.mp hj)] using he)
        have hc : C r m = 0 := by simp only [C,hzero,Complex.zero_re]
        rw [hc,mul_zero,abs_zero,ite_eq_right hhop,mul_zero]
    calc
      _ ≤ ∑ r ∈ J, |∑ m ∈ J, R r m*C r m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, ∑ m ∈ J, |R r m*C r m| := Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, ∑ m ∈ J, D*‖T‖*(if (r-m).natAbs ≤ M then ‖w r‖*‖w m‖ else 0) :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm => hrow r m hr hm
      _ = D*‖T‖*∑ r ∈ J, ∑ m ∈ J, if (r-m).natAbs ≤ M then ‖w r‖*‖w m‖ else 0 := by simp only [Finset.mul_sum]
      _ ≤ D*‖T‖*((2*(M : ℝ)+1)*μ) :=
        mul_le_mul_of_nonneg_left (finite_banded_quadratic_sum_le J M (fun r => ‖w r‖)) (mul_nonneg hD (norm_nonneg _))
      _ = _ := by dsimp only [finiteAxialWeightError,D]; ring
  have hAnti :
      σ*((inner ℂ (formGraphGrad 0 0 u) (T f)).re+(inner ℂ f (T (formGraphGrad 0 0 u))).re) =
      ∑ r ∈ J, ∑ m ∈ J, (p r+p m)*(inner ℂ (X r) (T (X m))).re := by
    change formGraphGrad 0 0 u = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • X r at hDf
    rw [hDf,hf]
    simp only [map_sum,map_smul]
    simp only [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [p,← hsign r hr,← hsign m hm]
    ring
  have hRewrite : (∑ r ∈ J, ∑ m ∈ J, (p r+p m)*(inner ℂ (X r) (T (X m))).re) =
      2*(inner ℂ W (T W)).re+Err := by
    simp only [W,Err,map_sum]
    simp only [sum_inner]
    simp only [inner_sum,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro m hm
    change (p r+p m)*(inner ℂ (X r) (T (X m))).re = 2*C r m+R r m*C r m
    rw [hC]
    dsimp only [R]
    rw [show 2*(axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re)+
        (axialNormalizedSameSignWeight r m-2)*(axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re) =
      (axialNormalizedSameSignWeight r m*axialGeometricWeight r m)*(inner ℂ (X r) (T (X m))).re from by ring]
    rw [axialNormalizedSameSignWeight,div_mul_cancel₀ _ (axialGeometricWeight_pos (hp r hr) (hp m hm)).ne']
  change _ ≤ σ*((inner ℂ (formGraphGrad 0 0 u) (T f)).re+(inner ℂ f (T (formGraphGrad 0 0 u))).re)
  rw [hAnti,hRewrite]
  have hFloor := axialProfileMultiplier_re_lower α hα ha W
  change a*‖W‖^2 ≤ (inner ℂ W (T W)).re at hFloor
  rw [hW] at hFloor
  have hErrLower : -(‖T‖*finiteAxialWeightError M N*μ) ≤ Err := (neg_le_neg hErrRows).trans (neg_abs_le _)
  calc
    _ ≤ (2*a-‖T‖*finiteAxialWeightError M N)*μ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hμ hbudget
    _ ≤ _ := by linarith only [hFloor,hErrLower]

end PeriodicAcoustic.Class37
