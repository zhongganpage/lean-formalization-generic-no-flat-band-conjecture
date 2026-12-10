import PeriodicAcoustic.Class36LayeredExample
import PeriodicAcoustic.Class38LayeredFirstChannelShell

/-! The finite Fourier, fixed-contrast example for the layered second
harmonic in Class 38. -/

noncomputable section

set_option maxHeartbeats 950000

open MeasureTheory Set UnitAddTorus
open scoped BigOperators Matrix ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance degreeTwoExampleCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The pure modes used in the first axial harmonic. -/
def degreeTwoExampleAxialMode : Index := ![1,0,0]
def degreeTwoExampleHorizontalMode : Index := ![0,1,0]
def degreeTwoExampleFirstPlus : Index := ![1,1,0]
def degreeTwoExampleFirstMinus : Index := ![-1,1,0]

/-- The travelling second axial harmonic has transverse frequency (N). -/
def degreeTwoExampleSecond (N : ℤ) : Index := ![2,N,0]

/-- The prescribed axial profile with first-harmonic amplitude (1/100)
and travelling second-harmonic amplitude (49/50). -/
def degreeTwoExampleProfile (N : ℤ) (x : Cell) : ℝ :=
  1+(1/100)*(mFourier degreeTwoExampleHorizontalMode x).im*(mFourier degreeTwoExampleAxialMode x).re+
    (49/50)*(mFourier (degreeTwoExampleSecond N) x).re

/-- The literal diagonal tensor with fixed first transverse entry. -/
def degreeTwoExampleField (B₀ : ℝ) (N : ℤ) : Field :=
  stationaryField (degreeTwoExampleProfile N)
    (layeredTransverseMatrix (fun _ => B₀) 0 Class36.layerExampleTransverse) 0

private theorem degreeTwoExample_mode_on_lift (n : Index) (x : Phase) :
    mFourier n (torusProjection x) =
      Complex.exp (((2*Real.pi*(∑ i, (n i : ℝ)*x i) : ℝ) : ℂ)*Complex.I) := by
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem degreeTwoExampleProfile_torusProjection (N : ℤ) (x : Phase) :
    degreeTwoExampleProfile N (torusProjection x) =
      1+(1/100)*Real.sin (2*Real.pi*x 1)*Real.cos (2*Real.pi*x 0)+
        (49/50)*Real.cos (2*Real.pi*(2*x 0+(N : ℝ)*x 1)) := by
  simp only [degreeTwoExampleProfile,degreeTwoExample_mode_on_lift,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,degreeTwoExampleHorizontalMode,
    degreeTwoExampleAxialMode,degreeTwoExampleSecond,Fin.sum_univ_three]
  have hv (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  norm_num [hv]

theorem degreeTwoExampleProfile_smooth (N : ℤ) :
    SmoothPeriodicScalar (fun x => (degreeTwoExampleProfile N x : ℂ)) := by
  let c : ℝ := 2*Real.pi
  have h0 : ContDiff ℝ ∞ (fun x : Phase => x 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ ∞ (fun x : Phase => x 1) := contDiff_apply ℝ ℝ 1
  have hf : ContDiff ℝ ∞ (fun x : Phase =>
      (1 : ℝ)+(1/100)*Real.sin (c*x 1)*Real.cos (c*x 0)+
        (49/50)*Real.cos (c*(2*x 0+(N : ℝ)*x 1))) :=
    (contDiff_const.add ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul h1))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul h0)))).add
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul ((contDiff_const.mul h0).add
          (contDiff_const.mul h1)))))
  change ContDiff ℝ ∞ (fun x : Phase => (degreeTwoExampleProfile N (torusProjection x) : ℂ))
  simp_rw [degreeTwoExampleProfile_torusProjection]
  exact Complex.ofRealCLM.contDiff.comp hf

theorem degreeTwoExampleProfile_continuous (N : ℤ) : Continuous (degreeTwoExampleProfile N) :=
  Complex.continuous_re.comp (degreeTwoExampleProfile_smooth N).continuous

/-- The same positive floor and upper bound work for every Fourier label. -/
theorem degreeTwoExampleProfile_bounds (N : ℤ) (x : Cell) :
    (1/100 : ℝ) ≤ degreeTwoExampleProfile N x ∧ degreeTwoExampleProfile N x ≤ 199/100 := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [degreeTwoExampleProfile_torusProjection]
  let s := Real.sin (2*Real.pi*y 1)
  let c := Real.cos (2*Real.pi*y 0)
  have hs : |s| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hc : |c| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hsc : |s*c| ≤ 1 := by
    rw [abs_mul,← one_mul (1 : ℝ)]
    exact mul_le_mul hs hc (abs_nonneg _) zero_le_one
  have hcos₁ := Real.neg_one_le_cos (2*Real.pi*(2*y 0+(N : ℝ)*y 1))
  have hcos₂ := Real.cos_le_one (2*Real.pi*(2*y 0+(N : ℝ)*y 1))
  change (1/100 : ℝ) ≤ 1+(1/100)*s*c+_ ∧ 1+(1/100)*s*c+_ ≤ 199/100
  constructor <;> linarith only [(abs_le.mp hsc).1,(abs_le.mp hsc).2,hcos₁,hcos₂]

theorem degreeTwoExampleField_eq (B₀ : ℝ) (N : ℤ) (x : Cell) (i j : Fin 3) :
    degreeTwoExampleField B₀ N x i j =
      Matrix.diagonal ![degreeTwoExampleProfile N x,B₀,Class36.layerExampleTransverse (x 2)] i j := by
  have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
  have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [degreeTwoExampleField,stationaryField,horizontalLift,layeredTransverseMatrix,transversePoint,
      Fin.sum_univ_two,h1,h2,Matrix.diagonal_apply]

theorem degreeTwoExampleField_elliptic (B₀ : ℝ) (hB₀ : 0 < B₀) (N : ℤ) :
    0 < min (1/100 : ℝ) B₀ ∧ RealElliptic (degreeTwoExampleField B₀ N) (min (1/100 : ℝ) B₀) := by
  refine ⟨lt_min (by norm_num) hB₀,fun x u => ?_⟩
  have h₀ := (min_le_left (1/100 : ℝ) B₀).trans (degreeTwoExampleProfile_bounds N x).1
  have h₁ := min_le_right (1/100 : ℝ) B₀
  have h₂ : min (1/100 : ℝ) B₀ ≤ Class36.layerExampleTransverse (x 2) :=
    (min_le_left (1/100 : ℝ) B₀).trans ((by norm_num : (1/100 : ℝ) ≤ 1).trans
      (Class36.layerExampleTransverse_floor (x 2)))
  have hvec (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [degreeTwoExampleField_eq,Fin.sum_univ_three,hvec,h02,h12,h20,h21]
  have n₀ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (u 0))
  have n₁ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 1))
  have n₂ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (u 2))
  norm_num [pow_two] at n₀ n₁ n₂ ⊢
  nlinarith only [n₀,n₁,n₂]

/-- At the first transverse coordinate zero the exact axial contrast is 99. -/
theorem degreeTwoExample_slice_contrast (N : ℤ) (z : ℝ) :
    let f : ℝ → ℝ := fun t => degreeTwoExampleProfile N (torusProjection ![t,0,z])
    IsLeast (Set.range f) (1/50) ∧ IsGreatest (Set.range f) (99/50) ∧
      ((99/50 : ℝ)/(1/50)) = 99 := by
  let f : ℝ → ℝ := fun t => degreeTwoExampleProfile N (torusProjection ![t,0,z])
  change IsLeast (Set.range f) (1/50) ∧ IsGreatest (Set.range f) (99/50) ∧ _
  have hf (t : ℝ) : f t = 1+(49/50)*Real.cos (2*Real.pi*(2*t)) := by
    simp [f,degreeTwoExampleProfile_torusProjection]
  refine ⟨⟨⟨1/4,?_⟩,?_⟩,⟨⟨0,?_⟩,?_⟩,by norm_num⟩
  · rw [hf,show 2*Real.pi*(2*(1/4)) = Real.pi by ring,Real.cos_pi]
    norm_num
  · rintro v ⟨t,rfl⟩
    rw [hf]
    linarith only [Real.neg_one_le_cos (2*Real.pi*(2*t))]
  · simp [hf]
    norm_num
  · rintro v ⟨t,rfl⟩
    rw [hf]
    linarith only [Real.cos_le_one (2*Real.pi*(2*t))]

theorem degreeTwoExampleProfile_finiteRealFourier (N : ℤ) : FiniteRealFourier (degreeTwoExampleProfile N) :=
  ((FiniteRealFourier.const 1).add
    (((FiniteRealFourier.const (1/100)).mul (FiniteRealFourier.sinMode degreeTwoExampleHorizontalMode)).mul
      (FiniteRealFourier.cosMode degreeTwoExampleAxialMode))).add
    ((FiniteRealFourier.const (49/50)).mul (FiniteRealFourier.cosMode (degreeTwoExampleSecond N)))

theorem degreeTwoExampleField_finiteRealFourier (B₀ : ℝ) (N : ℤ) (i j : Fin 3) :
    FiniteRealFourier (fun x => degreeTwoExampleField B₀ N x i j) := by
  have ht : FiniteRealFourier (fun x : Cell => Class36.layerExampleTransverse (x 2)) := by
    have he (x : Cell) : Class36.layerExampleTransverse (x 2) = Class36.layerExampleField 0 x 2 2 := by
      rw [Class36.layerExampleField_eq]
      rfl
    simp_rw [he]
    exact Class36.layerExampleField_finiteRealFourier 0 2 2
  fin_cases i <;> fin_cases j <;>
    simp [degreeTwoExampleField_eq,degreeTwoExampleProfile_finiteRealFourier,ht,FiniteRealFourier.const]

/-- The continuous envelope whose multiplication by the first transverse
conductivity gives the exact second axial slice coefficient. -/
def degreeTwoExampleGamma (B₀ : ℝ) (N : ℤ) : C(UnitAddCircle, ℂ) :=
  ((49/(100*B₀) : ℝ) : ℂ) • fourier N

theorem degreeTwoExampleGamma_fourierCoeff (B₀ : ℝ) (N q : ℤ) :
    fourierCoeff (degreeTwoExampleGamma B₀ N) q =
      if q = N then ((49/(100*B₀) : ℝ) : ℂ) else 0 := by
  change fourierCoeff (fun z : UnitAddCircle => ((49/(100*B₀) : ℝ) : ℂ)*fourier N z) q = _
  rw [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  by_cases h : q = N <;> simp [h]

theorem degreeTwoExampleGamma_summable (B₀ : ℝ) (N : ℤ) :
    Summable (fourierCoeff (degreeTwoExampleGamma B₀ N)) := by
  apply summable_of_ne_finset_zero (s := {N})
  intro q hq
  rw [degreeTwoExampleGamma_fourierCoeff,ite_eq_right]
  simpa using hq

theorem degreeTwoExampleGamma_fourierCoeff_eq_zero_below (B₀ : ℝ) {N q : ℤ} {M : ℕ}
    (hN : M ≤ N.natAbs) (hq : q.natAbs < M) :
    fourierCoeff (degreeTwoExampleGamma B₀ N) q = 0 := by
  rw [degreeTwoExampleGamma_fourierCoeff,ite_eq_right]
  rintro rfl
  exact (not_lt_of_ge hN) hq

private theorem example_ofReal_im (z : ℂ) :
    (z.im : ℂ) = -(Complex.I/2)*(z-(starRingEnd ℂ) z) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  all_goals ring

private def degreeTwoExamplePolynomial (N : ℤ) : C(Cell,ℂ) :=
  mFourier 0 + (-Complex.I/400) •
    (mFourier degreeTwoExampleFirstPlus + mFourier degreeTwoExampleFirstMinus -
      mFourier (-degreeTwoExampleFirstPlus) - mFourier (-degreeTwoExampleFirstMinus)) +
    (49/100 : ℂ) • (mFourier (degreeTwoExampleSecond N)+mFourier (-degreeTwoExampleSecond N))

private theorem degreeTwoExamplePolynomial_apply (N : ℤ) (x : Cell) :
    degreeTwoExamplePolynomial N x = (degreeTwoExampleProfile N x : ℂ) := by
  have hp : degreeTwoExampleFirstPlus =
      degreeTwoExampleHorizontalMode+degreeTwoExampleAxialMode := by decide
  have hm : degreeTwoExampleFirstMinus =
      degreeTwoExampleHorizontalMode-degreeTwoExampleAxialMode := by decide
  simp only [degreeTwoExamplePolynomial,degreeTwoExampleProfile,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,mFourier_zero,
    ContinuousMap.one_apply,Complex.re_eq_add_conj,example_ofReal_im,hp,hm]
  rw [show -(degreeTwoExampleHorizontalMode+degreeTwoExampleAxialMode) =
      -degreeTwoExampleHorizontalMode+(-degreeTwoExampleAxialMode) by abel,
    show -(degreeTwoExampleHorizontalMode-degreeTwoExampleAxialMode) =
      -degreeTwoExampleHorizontalMode+degreeTwoExampleAxialMode by abel]
  simp only [sub_eq_add_neg,mFourier_add,mFourier_neg]
  ring

private def degreeTwoExampleCoeff (n : Index) : C(Cell,ℂ) →L[ℂ] ℂ :=
  (coefficientCLM n).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem degreeTwoExampleCoeff_apply (n : Index) (f : C(Cell,ℂ)) :
    degreeTwoExampleCoeff n f = mFourierCoeff f n := by
  simp only [degreeTwoExampleCoeff,ContinuousLinearMap.comp_apply,coefficientCLM_apply,mFourierCoeff_toLp]

private theorem degreeTwoExampleCoeff_mode (n m : Index) :
    degreeTwoExampleCoeff n (mFourier m) = if n = m then 1 else 0 := by
  change coefficientCLM n (mFourierLp 2 m) = _
  rw [coefficientCLM_apply,← coe_mFourierBasis,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n = m <;> simp [h]

/-- The actual axial entry has exactly the seven indicated Fourier terms. -/
theorem degreeTwoExampleProfile_coeff (N : ℤ) (n : Index) :
    axialProfileCoeff (degreeTwoExampleProfile N) n =
      (if n = 0 then 1 else 0) +
      (-Complex.I/400) *
        ((if n = degreeTwoExampleFirstPlus then 1 else 0)+(if n = degreeTwoExampleFirstMinus then 1 else 0)-
          (if n = -degreeTwoExampleFirstPlus then 1 else 0)-(if n = -degreeTwoExampleFirstMinus then 1 else 0)) +
      (49/100 : ℂ) *
        ((if n = degreeTwoExampleSecond N then 1 else 0)+(if n = -degreeTwoExampleSecond N then 1 else 0)) := by
  have h : axialProfileCoeff (degreeTwoExampleProfile N) n =
      degreeTwoExampleCoeff n (degreeTwoExamplePolynomial N) := by
    rw [degreeTwoExampleCoeff_apply,axialProfileCoeff]
    congr 1
    funext x
    exact (degreeTwoExamplePolynomial_apply N x).symm
  rw [h]
  simp only [degreeTwoExamplePolynomial,map_add,map_sub,map_smul,smul_eq_mul,degreeTwoExampleCoeff_mode]

theorem degreeTwoExampleProfile_axial_degree (N : ℤ) : AxialProfileDegree 2 (degreeTwoExampleProfile N) := by
  intro n hn
  rw [degreeTwoExampleProfile_coeff]
  have h₀ : n ≠ 0 := by
    rintro rfl
    norm_num at hn
  have h₁ : n ≠ degreeTwoExampleFirstPlus := by
    rintro rfl
    norm_num [degreeTwoExampleFirstPlus] at hn
  have h₂ : n ≠ degreeTwoExampleFirstMinus := by
    rintro rfl
    norm_num [degreeTwoExampleFirstMinus] at hn
  have h₃ : n ≠ -degreeTwoExampleFirstPlus := by
    rintro rfl
    norm_num [degreeTwoExampleFirstPlus] at hn
  have h₄ : n ≠ -degreeTwoExampleFirstMinus := by
    rintro rfl
    norm_num [degreeTwoExampleFirstMinus] at hn
  have h₅ : n ≠ degreeTwoExampleSecond N := by
    rintro rfl
    norm_num [degreeTwoExampleSecond] at hn
  have h₆ : n ≠ -degreeTwoExampleSecond N := by
    rintro rfl
    norm_num [degreeTwoExampleSecond] at hn
  simp [h₀,h₁,h₂,h₃,h₄,h₅,h₆]

private theorem example_coeff_firstPlus (B₀ : ℝ) (N : ℤ) :
    fieldFourierCoeff (degreeTwoExampleField B₀ N) degreeTwoExampleFirstPlus 0 0 = -Complex.I/400 := by
  have h : fieldFourierCoeff (degreeTwoExampleField B₀ N) degreeTwoExampleFirstPlus 0 0 =
      axialProfileCoeff (degreeTwoExampleProfile N) degreeTwoExampleFirstPlus := by
    unfold fieldFourierCoeff axialProfileCoeff
    congr 1
    funext x
    rw [degreeTwoExampleField_eq]
    rfl
  rw [h,degreeTwoExampleProfile_coeff]
  have h0 : degreeTwoExampleFirstPlus ≠ 0 := by decide
  have h1 : degreeTwoExampleFirstPlus ≠ degreeTwoExampleFirstMinus := by decide
  have h2 : degreeTwoExampleFirstPlus ≠ -degreeTwoExampleFirstPlus := by decide
  have h3 : degreeTwoExampleFirstPlus ≠ -degreeTwoExampleFirstMinus := by decide
  have h4 : degreeTwoExampleFirstPlus ≠ degreeTwoExampleSecond N := by
    intro he
    have hh := congrFun he 0
    norm_num [degreeTwoExampleFirstPlus,degreeTwoExampleSecond] at hh
  have h5 : degreeTwoExampleFirstPlus ≠ -degreeTwoExampleSecond N := by
    intro he
    have hh := congrFun he 0
    norm_num [degreeTwoExampleFirstPlus,degreeTwoExampleSecond] at hh
  simp [h0,h1,h2,h3,h4,h5]

private theorem example_coeff_firstMinus (B₀ : ℝ) (N : ℤ) :
    fieldFourierCoeff (degreeTwoExampleField B₀ N) degreeTwoExampleFirstMinus 0 0 = -Complex.I/400 := by
  have h : fieldFourierCoeff (degreeTwoExampleField B₀ N) degreeTwoExampleFirstMinus 0 0 =
      axialProfileCoeff (degreeTwoExampleProfile N) degreeTwoExampleFirstMinus := by
    unfold fieldFourierCoeff axialProfileCoeff
    congr 1
    funext x
    rw [degreeTwoExampleField_eq]
    rfl
  rw [h,degreeTwoExampleProfile_coeff]
  have h0 : degreeTwoExampleFirstMinus ≠ 0 := by decide
  have h1 : degreeTwoExampleFirstMinus ≠ degreeTwoExampleFirstPlus := by decide
  have h2 : degreeTwoExampleFirstMinus ≠ -degreeTwoExampleFirstPlus := by decide
  have h3 : degreeTwoExampleFirstMinus ≠ -degreeTwoExampleFirstMinus := by decide
  have h4 : degreeTwoExampleFirstMinus ≠ degreeTwoExampleSecond N := by
    intro he
    have hh := congrFun he 0
    norm_num [degreeTwoExampleFirstMinus,degreeTwoExampleSecond] at hh
  have h5 : degreeTwoExampleFirstMinus ≠ -degreeTwoExampleSecond N := by
    intro he
    have hh := congrFun he 0
    norm_num [degreeTwoExampleFirstMinus,degreeTwoExampleSecond] at hh
  simp [h0,h1,h2,h3,h4,h5]

private theorem example_coeff_layer (B₀ : ℝ) (N : ℤ) :
    fieldFourierCoeff (degreeTwoExampleField B₀ N) Class36.layerExampleLayerMode 2 2 = (1/2 : ℂ) := by
  rw [← Class36.layerExampleField_layerMode_coefficient 0]
  unfold fieldFourierCoeff
  congr 1
  funext x
  rw [degreeTwoExampleField_eq,Class36.layerExampleField_eq]
  rfl

/-- Every frequency choice gives full spatial Fourier span. -/
theorem degreeTwoExampleField_full_spatial_fourier_span (B₀ : ℝ) (N : ℤ) :
    Submodule.span ℝ {v : Phase | ∃ n : Index,
      v = (fun i => (n i : ℝ)) ∧ ∃ i j, fieldFourierCoeff (degreeTwoExampleField B₀ N) n i j ≠ 0} = ⊤ := by
  let K : Set Phase := {v | ∃ n : Index, v = (fun i => (n i : ℝ)) ∧
    ∃ i j, fieldFourierCoeff (degreeTwoExampleField B₀ N) n i j ≠ 0}
  let v₁ : Phase := ![1,1,0]
  let v₂ : Phase := ![-1,1,0]
  let v₃ : Phase := ![0,0,1]
  have h₁ : v₁ ∈ K := by
    refine ⟨degreeTwoExampleFirstPlus,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₁,degreeTwoExampleFirstPlus]
    · rw [example_coeff_firstPlus]
      exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  have h₂ : v₂ ∈ K := by
    refine ⟨degreeTwoExampleFirstMinus,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₂,degreeTwoExampleFirstMinus]
    · rw [example_coeff_firstMinus]
      exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
  have h₃ : v₃ ∈ K := by
    refine ⟨Class36.layerExampleLayerMode,?_,2,2,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₃,Class36.layerExampleLayerMode]
    · rw [example_coeff_layer]
      norm_num
  change Submodule.span ℝ K = ⊤
  apply top_unique
  intro v _
  have hv : v = ((v 0+v 1)/2) • v₁ + ((v 1-v 0)/2) • v₂ + v 2 • v₃ := by
    funext i
    fin_cases i <;> simp [v₁,v₂,v₃,Pi.add_apply,smul_eq_mul] <;> ring
  rw [hv]
  exact ((Submodule.span ℝ K).add_mem
    ((Submodule.span ℝ K).add_mem ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₁))
      ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₂)))
    ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₃)))

private def exampleCircleCoeff (q : ℤ) : C(UnitAddCircle,ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (fourierBasis q : LayeredCircleL2)).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem exampleCircleCoeff_apply (q : ℤ) (f : C(UnitAddCircle,ℂ)) :
    exampleCircleCoeff q f = fourierCoeff f q := by
  change inner ℂ (fourierBasis q) ((ContinuousMap.toLp 2 volume ℂ f) : LayeredCircleL2) = _
  rw [← HilbertBasis.repr_apply_apply,fourierBasis_repr]
  exact fourierCoeff_toLp f q

private theorem exampleCircleCoeff_mode (q n : ℤ) :
    exampleCircleCoeff q (fourier n) = if q = n then 1 else 0 := by
  rw [exampleCircleCoeff_apply,fourierCoeff_fourier,Pi.single_apply]

private def exampleSlicePolynomial (N : ℤ) (y : TransverseCell) : C(UnitAddCircle,ℂ) :=
  fourier 0 +
    (((fourier 1 (y 0)).im/200 : ℝ) : ℂ) • (fourier 1+fourier (-1)) +
    (49/100 : ℂ) • (fourier N (y 0) • fourier 2+fourier (-N) (y 0) • fourier (-2))

private theorem exampleSlicePolynomial_apply (N : ℤ) (y : TransverseCell) (t : UnitAddCircle) :
    exampleSlicePolynomial N y t = (degreeTwoExampleProfile N (axialCirclePoint t y) : ℂ) := by
  have hx : axialCirclePoint t y 1 = y 0 := rfl
  have hy : axialCirclePoint t y 0 = t := rfl
  have h0 : mFourier degreeTwoExampleHorizontalMode (axialCirclePoint t y) = fourier 1 (y 0) := by
    simp [mFourier,degreeTwoExampleHorizontalMode,Fin.prod_univ_three,hx]
  have h1 : mFourier degreeTwoExampleAxialMode (axialCirclePoint t y) = fourier 1 t := by
    simp [mFourier,degreeTwoExampleAxialMode,Fin.prod_univ_three,hy]
  have h2 : mFourier (degreeTwoExampleSecond N) (axialCirclePoint t y) = fourier 2 t*fourier N (y 0) := by
    simp [mFourier,degreeTwoExampleSecond,Fin.prod_univ_three,hx,hy]
  simp only [exampleSlicePolynomial,degreeTwoExampleProfile,h0,h1,h2,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,fourier_zero,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.re_eq_add_conj,map_mul,fourier_neg]
  ring

/-- The actual coefficient on every slice is the single travelling
transverse mode at the prescribed amplitude. -/
theorem degreeTwoExampleProfile_second_slice_coeff (N : ℤ) (y : TransverseCell) :
    axialSliceFourierCoeff (degreeTwoExampleProfile N) y 2 = (49/100 : ℂ)*fourier N (y 0) := by
  have h : axialSliceFourierCoeff (degreeTwoExampleProfile N) y 2 =
      exampleCircleCoeff 2 (exampleSlicePolynomial N y) := by
    rw [exampleCircleCoeff_apply,axialSliceFourierCoeff]
    congr 1
    funext t
    exact (exampleSlicePolynomial_apply N y t).symm
  rw [h]
  norm_num [exampleSlicePolynomial,map_add,map_smul,smul_eq_mul,exampleCircleCoeff_mode]

/-- This is the exact envelope factorization used by the layered
second-harmonic comparison. -/
theorem degreeTwoExampleProfile_second_slice_factor (B₀ : ℝ) (hB₀ : B₀ ≠ 0)
    (N : ℤ) (y : TransverseCell) :
    axialSliceFourierCoeff (degreeTwoExampleProfile N) y 2 =
      (B₀ : ℂ)*degreeTwoExampleGamma B₀ N (y 0) := by
  rw [degreeTwoExampleProfile_second_slice_coeff]
  simp only [degreeTwoExampleGamma,ContinuousMap.smul_apply,smul_eq_mul,← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul,show B₀*(49/(100*B₀)) = (49/100 : ℝ) by field_simp]
  norm_num

/-- The normalized Haar (L^2) norm of the envelope is independent of
the location of its sole Fourier mode. -/
theorem degreeTwoExampleGamma_l2_norm (B₀ : ℝ) (hB₀ : 0 < B₀) (N : ℤ) :
    ‖(ContinuousMap.toLp 2 (volume : Measure UnitAddCircle) ℂ
      (degreeTwoExampleGamma B₀ N) : LayeredCircleL2)‖ = 49/(100*B₀) := by
  have hf : (ContinuousMap.toLp 2 (volume : Measure UnitAddCircle) ℂ
      (fourier N) : LayeredCircleL2) = fourierBasis N := by
    rw [coe_fourierBasis]
    rfl
  rw [degreeTwoExampleGamma,map_smul,norm_smul,hf,fourierBasis.orthonormal.norm_eq_one,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem degreeTwoExampleTransverse_smooth :
    ContDiff ℝ ∞ (fun t : ℝ => Class36.layerExampleTransverse (t : UnitAddCircle)) := by
  simp_rw [Class36.layerExampleTransverse_coe]
  exact contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

end PeriodicAcoustic.Class38

