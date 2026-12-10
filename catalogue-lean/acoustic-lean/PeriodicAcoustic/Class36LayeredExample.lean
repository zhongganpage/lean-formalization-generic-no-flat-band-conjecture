import PeriodicAcoustic.Class36AllEnergyFirstMoment
import PeriodicAcoustic.SmoothPassiveSolenoidalReduction
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The literal finite Fourier example from Class 36. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators Matrix ContDiff

namespace PeriodicAcoustic.Class36

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance layerExampleCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The example's first axial harmonic, at frequency (1,1,0). -/
def layerExampleFirstMode : Index := ![1,1,0]

/-- The transverse layer mode and the pure second axial mode. -/
def layerExampleLayerMode : Index := ![0,0,1]

def layerExampleSecondMode : Index := ![2,0,0]

/-- The literal positive-profile candidate, written using torus characters. -/
def layerExampleProfile (ε : ℝ) (x : Cell) : ℝ :=
  1+(49/50)*(mFourier layerExampleFirstMode x).re +
    ε*((mFourier layerExampleLayerMode x).im*(mFourier layerExampleSecondMode x).re)

/-- The transverse conductivity varies only in the last coordinate. -/
def layerExampleTransverse (z : UnitAddCircle) : ℝ := 2+(fourier 1 z).re

/-- The zero-slope physical tensor of the example. -/
def layerExampleField (ε : ℝ) : Field :=
  stationaryField (layerExampleProfile ε)
    (layeredTransverseMatrix layerExampleTransverse 0 layerExampleTransverse) 0

private theorem mFourier_torusProjection_exp (n : Index) (x : Phase) :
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

/-- The exact real-lift formula from the source. -/
theorem layerExampleProfile_torusProjection (ε : ℝ) (x : Phase) :
    layerExampleProfile ε (torusProjection x) =
      1+(49/50)*Real.cos (2*Real.pi*(x 0+x 1)) +
        ε*Real.sin (2*Real.pi*x 2)*Real.cos (4*Real.pi*x 0) := by
  simp only [layerExampleProfile,mFourier_torusProjection_exp,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    layerExampleFirstMode,layerExampleLayerMode,layerExampleSecondMode,Fin.sum_univ_three]
  have hv (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  norm_num [hv]
  ring_nf

theorem layerExampleTransverse_coe (t : ℝ) :
    layerExampleTransverse (t : UnitAddCircle) = 2+Real.cos (2*Real.pi*t) := by
  simp only [layerExampleTransverse,fourier_coe_apply,Complex.ofReal_one,div_one,Int.cast_one,mul_one]
  rw [show (2 : ℂ)*Real.pi*Complex.I*t = ((2*Real.pi*t : ℝ) : ℂ)*Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- The example has exactly the displayed diagonal physical tensor. -/
theorem layerExampleField_eq (ε : ℝ) (x : Cell) (i j : Fin 3) :
    layerExampleField ε x i j =
      Matrix.diagonal ![layerExampleProfile ε x,layerExampleTransverse (x 2),
        layerExampleTransverse (x 2)] i j := by
  have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
  have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
  fin_cases i <;> fin_cases j <;>
    norm_num [layerExampleField,stationaryField,horizontalLift,layeredTransverseMatrix,transversePoint,
      Fin.sum_univ_two,h1,h2,Matrix.diagonal_apply]

/-- A single explicit amplitude range guarantees strict positivity. -/
theorem layerExampleProfile_floor (ε : ℝ) (x : Cell) :
    (1/50 : ℝ)-|ε| ≤ layerExampleProfile ε x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [layerExampleProfile_torusProjection]
  have h₀ := Real.neg_one_le_cos (2*Real.pi*(y 0+y 1))
  have hp : |ε*Real.sin (2*Real.pi*y 2)*Real.cos (4*Real.pi*y 0)| ≤ |ε| := by
    rw [abs_mul,abs_mul]
    have h₁ := abs_le.mpr ⟨Real.neg_one_le_sin (2*Real.pi*y 2),Real.sin_le_one (2*Real.pi*y 2)⟩
    have h₂ := abs_le.mpr ⟨Real.neg_one_le_cos (4*Real.pi*y 0),Real.cos_le_one (4*Real.pi*y 0)⟩
    calc
      _ ≤ (|ε| * 1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  linarith only [h₀,(abs_le.mp hp).1]

theorem layerExampleTransverse_floor (z : UnitAddCircle) : 1 ≤ layerExampleTransverse z := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [layerExampleTransverse_coe]
  linarith only [Real.neg_one_le_cos (2*Real.pi*t)]

/-- The displayed explicit ellipticity floor works on the full physical torus. -/
theorem layerExampleField_elliptic (ε : ℝ) (hε : |ε| < 1/50) :
    0 < 1/50-|ε| ∧ RealElliptic (layerExampleField ε) (1/50-|ε|) := by
  refine ⟨sub_pos.mpr hε,fun x u => ?_⟩
  have h₀ := layerExampleProfile_floor ε x
  have h₁ : 1/50-|ε| ≤ layerExampleTransverse (x 2) := by
    have h := layerExampleTransverse_floor (x 2)
    linarith [abs_nonneg ε]
  have hvec (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [layerExampleField_eq,Fin.sum_univ_three,hvec,h02,h12,h20,h21]
  have n₀ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (u 0))
  have n₁ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 1))
  have n₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 2))
  norm_num [pow_two] at n₀ n₁ n₂ ⊢
  nlinarith only [n₀,n₁,n₂]

private theorem layerExampleLayerMode_apply (x : Cell) :
    mFourier layerExampleLayerMode x = fourier 1 (x 2) := by
  simp [mFourier,layerExampleLayerMode,Fin.prod_univ_three]

/-- The Fourier finiteness of the literal axial profile. -/
theorem layerExampleProfile_finiteRealFourier (ε : ℝ) : FiniteRealFourier (layerExampleProfile ε) :=
  ((FiniteRealFourier.const 1).add
    ((FiniteRealFourier.const (49/50)).mul (FiniteRealFourier.cosMode layerExampleFirstMode))).add
    ((FiniteRealFourier.const ε).mul ((FiniteRealFourier.sinMode layerExampleLayerMode).mul
      (FiniteRealFourier.cosMode layerExampleSecondMode)))

/-- Every entry of the actual tensor has finite Fourier support. -/
theorem layerExampleField_finiteRealFourier (ε : ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => layerExampleField ε x i j) := by
  have ht : FiniteRealFourier (fun x : Cell => layerExampleTransverse (x 2)) := by
    simpa only [layerExampleTransverse,layerExampleLayerMode_apply] using
      (FiniteRealFourier.const 2).add (FiniteRealFourier.cosMode layerExampleLayerMode)
  fin_cases i <;> fin_cases j <;>
    simp [layerExampleField_eq,layerExampleProfile_finiteRealFourier,ht,FiniteRealFourier.const]

/-- At every last-coordinate-zero slice the exact min and max are
1/50 and 99/50, so the axial contrast is exactly 99. -/
theorem layerExample_slice_contrast (ε y : ℝ) :
    let f : ℝ → ℝ := fun t => layerExampleProfile ε (torusProjection ![t,y,0])
    IsLeast (Set.range f) (1/50) ∧ IsGreatest (Set.range f) (99/50) ∧
      ((99/50 : ℝ)/(1/50)) = 99 := by
  let f : ℝ → ℝ := fun t => layerExampleProfile ε (torusProjection ![t,y,0])
  change IsLeast (Set.range f) (1/50) ∧ IsGreatest (Set.range f) (99/50) ∧ ((99/50 : ℝ)/(1/50)) = 99
  have hf (t : ℝ) : f t = 1+(49/50)*Real.cos (2*Real.pi*(t+y)) := by
    simp [f,layerExampleProfile_torusProjection]
  refine ⟨⟨⟨1/2-y,?_⟩,?_⟩,⟨⟨-y,?_⟩,?_⟩,by norm_num⟩
  · rw [hf,show 2*Real.pi*(1/2-y+y) = Real.pi by ring,Real.cos_pi]
    norm_num
  · rintro v ⟨t,rfl⟩
    rw [hf]
    linarith [Real.neg_one_le_cos (2*Real.pi*(t+y))]
  · rw [hf,neg_add_cancel,mul_zero,Real.cos_zero]
    norm_num
  · rintro v ⟨t,rfl⟩
    rw [hf]
    linarith [Real.cos_le_one (2*Real.pi*(t+y))]

private def exampleFourierFunctional (n : Index) : C(Cell,ℂ) →L[ℂ] ℂ :=
  (coefficientCLM n).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem exampleFourierFunctional_apply (n : Index) (f : C(Cell,ℂ)) :
    exampleFourierFunctional n f = mFourierCoeff f n := by
  simp only [exampleFourierFunctional,ContinuousLinearMap.comp_apply,coefficientCLM_apply,mFourierCoeff_toLp]

private theorem exampleFourierFunctional_mode (n m : Index) :
    exampleFourierFunctional n (mFourier m) = if n = m then 1 else 0 := by
  classical
  change coefficientCLM n (mFourierLp 2 m) = _
  rw [coefficientCLM_apply,← coe_mFourierBasis,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n = m <;> simp [h]

private theorem ofReal_im_as_sub_conj (z : ℂ) :
    (z.im : ℂ) = -(Complex.I/2)*(z-(starRingEnd ℂ) z) := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  all_goals ring

private def profilePolynomial (ε : ℝ) : C(Cell,ℂ) :=
  mFourier 0 + (49/100 : ℂ) • (mFourier layerExampleFirstMode + mFourier (-layerExampleFirstMode)) +
    ((ε : ℂ)*(-Complex.I/4)) •
      (mFourier (layerExampleLayerMode+layerExampleSecondMode) +
        mFourier (layerExampleLayerMode+(-layerExampleSecondMode)) -
        mFourier ((-layerExampleLayerMode)+layerExampleSecondMode) -
        mFourier ((-layerExampleLayerMode)+(-layerExampleSecondMode)))

private theorem profilePolynomial_apply (ε : ℝ) (x : Cell) :
    profilePolynomial ε x = (layerExampleProfile ε x : ℂ) := by
  simp only [profilePolynomial,layerExampleProfile,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_ofNat,mFourier_zero,ContinuousMap.one_apply,
    Complex.re_eq_add_conj,ofReal_im_as_sub_conj]
  simp only [mFourier_add,mFourier_neg]
  ring

private def layerPolynomial : C(Cell,ℂ) :=
  (2 : ℂ) • mFourier 0 + (1/2 : ℂ) •
    (mFourier layerExampleLayerMode + mFourier (-layerExampleLayerMode))

private theorem layerPolynomial_apply (x : Cell) :
    layerPolynomial x = (layerExampleTransverse (x 2) : ℂ) := by
  simp only [layerPolynomial,layerExampleTransverse,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Complex.ofReal_add,Complex.ofReal_ofNat,mFourier_zero,ContinuousMap.one_apply,
    Complex.re_eq_add_conj,mFourier_neg,layerExampleLayerMode_apply,mul_one]
  ring

private theorem fieldFourierCoeff_axial (ε : ℝ) (n : Index) :
    fieldFourierCoeff (layerExampleField ε) n 0 0 = exampleFourierFunctional n (profilePolynomial ε) := by
  rw [exampleFourierFunctional_apply,fieldFourierCoeff]
  congr 1
  funext x
  rw [profilePolynomial_apply,layerExampleField_eq]
  rfl

private theorem fieldFourierCoeff_layer (ε : ℝ) (n : Index) :
    fieldFourierCoeff (layerExampleField ε) n 1 1 = exampleFourierFunctional n layerPolynomial := by
  rw [exampleFourierFunctional_apply,fieldFourierCoeff]
  congr 1
  funext x
  rw [layerPolynomial_apply,layerExampleField_eq]
  rfl

/-- The actual first harmonic coefficient is 49/100. -/
theorem layerExampleField_firstMode_coefficient (ε : ℝ) :
    fieldFourierCoeff (layerExampleField ε) layerExampleFirstMode 0 0 = (49/100 : ℂ) := by
  rw [fieldFourierCoeff_axial]
  unfold profilePolynomial
  simp only [map_add,map_sub,map_smul,smul_eq_mul,exampleFourierFunctional_mode]
  have h0 : layerExampleFirstMode ≠ 0 := by decide
  have hp : layerExampleFirstMode ≠ -layerExampleFirstMode := by decide
  have h₁ : layerExampleFirstMode ≠ layerExampleLayerMode+layerExampleSecondMode := by decide
  have h₂ : layerExampleFirstMode ≠ layerExampleLayerMode+(-layerExampleSecondMode) := by decide
  have h₃ : layerExampleFirstMode ≠ (-layerExampleLayerMode)+layerExampleSecondMode := by decide
  have h₄ : layerExampleFirstMode ≠ (-layerExampleLayerMode)+(-layerExampleSecondMode) := by decide
  simp [h0,hp,h₁,h₂,h₃,h₄]

/-- The actual mixed second harmonic coefficient is nonzero for ε ≠ 0. -/
theorem layerExampleField_secondMode_coefficient (ε : ℝ) :
    fieldFourierCoeff (layerExampleField ε) (layerExampleLayerMode+layerExampleSecondMode) 0 0 =
      (ε : ℂ)*(-Complex.I/4) := by
  rw [fieldFourierCoeff_axial]
  unfold profilePolynomial
  simp only [map_add,map_sub,map_smul,smul_eq_mul,exampleFourierFunctional_mode]
  let p := layerExampleLayerMode+layerExampleSecondMode
  have h0 : p ≠ 0 := by decide
  have hp : p ≠ layerExampleFirstMode := by decide
  have hn : p ≠ -layerExampleFirstMode := by decide
  have h₂ : p ≠ layerExampleLayerMode+(-layerExampleSecondMode) := by decide
  have h₃ : p ≠ (-layerExampleLayerMode)+layerExampleSecondMode := by decide
  have h₄ : p ≠ (-layerExampleLayerMode)+(-layerExampleSecondMode) := by decide
  change (if p = 0 then 1 else 0) + (49/100 : ℂ)*
    ((if p = layerExampleFirstMode then 1 else 0)+(if p = -layerExampleFirstMode then 1 else 0)) +
      (ε : ℂ)*(-Complex.I/4)*((if p = p then 1 else 0) +
      (if p = layerExampleLayerMode+(-layerExampleSecondMode) then 1 else 0) -
      (if p = (-layerExampleLayerMode)+layerExampleSecondMode then 1 else 0) -
      (if p = (-layerExampleLayerMode)+(-layerExampleSecondMode) then 1 else 0)) = _
  simp [h0,hp,hn,h₂,h₃,h₄]

/-- The actual transverse layer coefficient is 1/2. -/
theorem layerExampleField_layerMode_coefficient (ε : ℝ) :
    fieldFourierCoeff (layerExampleField ε) layerExampleLayerMode 1 1 = (1/2 : ℂ) := by
  rw [fieldFourierCoeff_layer]
  unfold layerPolynomial
  simp only [map_add,map_smul,smul_eq_mul,exampleFourierFunctional_mode]
  have h0 : layerExampleLayerMode ≠ 0 := by decide
  have hn : layerExampleLayerMode ≠ -layerExampleLayerMode := by decide
  simp [h0,hn]

/-- The nonzero tensor Fourier frequencies span all three real spatial
directions as soon as the second harmonic has nonzero amplitude. -/
theorem layerExampleField_full_spatial_fourier_span {ε : ℝ} (hε : ε ≠ 0) :
    Submodule.span ℝ {v : Phase | ∃ n : Index,
      v = (fun i => (n i : ℝ)) ∧ ∃ i j, fieldFourierCoeff (layerExampleField ε) n i j ≠ 0} = ⊤ := by
  let K : Set Phase := {v | ∃ n : Index, v = (fun i => (n i : ℝ)) ∧
    ∃ i j, fieldFourierCoeff (layerExampleField ε) n i j ≠ 0}
  let v₁ : Phase := ![1,1,0]
  let v₂ : Phase := ![2,0,1]
  let v₃ : Phase := ![0,0,1]
  have h₁ : v₁ ∈ K := by
    refine ⟨layerExampleFirstMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₁,layerExampleFirstMode]
    · rw [layerExampleField_firstMode_coefficient]
      norm_num
  have h₂ : v₂ ∈ K := by
    refine ⟨layerExampleLayerMode+layerExampleSecondMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₂,layerExampleLayerMode,layerExampleSecondMode]
    · rw [layerExampleField_secondMode_coefficient]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hε)
        (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))
  have h₃ : v₃ ∈ K := by
    refine ⟨layerExampleLayerMode,?_,1,1,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₃,layerExampleLayerMode]
    · rw [layerExampleField_layerMode_coefficient]
      norm_num
  change Submodule.span ℝ K = ⊤
  apply top_unique
  intro v _
  have hv : v = v 1 • v₁ + ((v 0-v 1)/2) • v₂ +
      (v 2-(v 0-v 1)/2) • v₃ := by
    funext i
    fin_cases i <;> simp [v₁,v₂,v₃,Pi.add_apply,smul_eq_mul]
  rw [hv]
  exact ((Submodule.span ℝ K).add_mem
    ((Submodule.span ℝ K).add_mem ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₁))
      ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₂)))
    ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span h₃)))

private def layerExampleQuadratic (ε : ℝ) (x w : Phase) : ℝ :=
  ∑ i, ∑ j, layerExampleField ε (torusProjection x) i j*(w i*w j)

private theorem layerExampleQuadratic_eq (ε : ℝ) (x w : Phase) :
    layerExampleQuadratic ε x w =
      layerExampleProfile ε (torusProjection x)*w 0^2 +
        layerExampleTransverse ((x 2 : ℝ) : UnitAddCircle)*(w 1^2+w 2^2) := by
  have hvec (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [layerExampleQuadratic,layerExampleField_eq,Fin.sum_univ_three,hvec,h02,h12,h20,h21,torusProjection]
  ring

/-- The quadratic restriction to the orthogonal covectors of v is
stationary under translation in direction v. -/
def LayerExampleRestrictionStationary (ε : ℝ) (v : Phase) : Prop :=
  ∀ (x : Phase) (r : ℝ) (w : Phase), (∑ i, w i*v i) = 0 →
    layerExampleQuadratic ε (x+r • v) w = layerExampleQuadratic ε x w

/-- Every stationary transverse restriction of the example is in the
original axial direction, independently of the length of v. -/
theorem layerExample_stationary_transverse_direction_eq_axial {ε : ℝ} (hε : ε ≠ 0)
    (v : Phase) (hst : LayerExampleRestrictionStationary ε v) : v 1 = 0 ∧ v 2 = 0 := by
  have hv₂ : v 2 = 0 := by
    by_contra hv
    let r : ℝ := 1/(2*v 2)
    let w : Phase := ![0,-v 2,v 1]
    have hw : ∑ i, w i*v i = 0 := by
      have hv2 (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
      simp [Fin.sum_univ_three,w,hv2]
      ring
    have he := hst 0 r w hw
    have hx : (0+r • v : Phase) 2 = 1/2 := by
      simp only [zero_add,Pi.smul_apply,smul_eq_mul,r]
      field_simp
    rw [layerExampleQuadratic_eq,layerExampleQuadratic_eq,hx] at he
    have hw0 : w 0 = 0 := rfl
    have hw1 : w 1 = -v 2 := rfl
    have hw2 : w 2 = v 1 := rfl
    norm_num [hw0,hw1,hw2,layerExampleTransverse_coe,show 2*Real.pi*(1/2) = Real.pi by ring,
      Real.cos_pi,Real.cos_zero] at he
    have hT0 : layerExampleTransverse 0 = 3 := by
      change layerExampleTransverse ((0 : ℝ) : UnitAddCircle) = 3
      rw [layerExampleTransverse_coe]
      norm_num [Real.cos_zero]
    rw [hT0] at he
    nlinarith only [he,sq_pos_of_ne_zero hv,sq_nonneg (v 1)]
  refine ⟨?_,hv₂⟩
  by_contra hv₁
  let w : Phase := ![v 1,-v 0,0]
  have hw : ∑ i, w i*v i = 0 := by
    have hv2 (a b c : ℝ) : (![a,b,c] : Phase) 2 = c := rfl
    simp [Fin.sum_univ_three,w,hv2]
    ring
  have hα (x : Phase) (r : ℝ) :
      layerExampleProfile ε (torusProjection (x+r • v)) = layerExampleProfile ε (torusProjection x) := by
    have he := hst x r w hw
    have hx : (x+r • v) 2 = x 2 := by simp [hv₂,Pi.add_apply,smul_eq_mul]
    rw [layerExampleQuadratic_eq,layerExampleQuadratic_eq,hx] at he
    have hw0 : w 0 = v 1 := rfl
    have hw2 : w 2 = 0 := rfl
    rw [hw0,hw2,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hv₁) (add_right_cancel he)
  have hs : v 0+v 1 = 0 := by
    by_contra hv
    let r : ℝ := 1/(2*(v 0+v 1))
    have he := hα 0 r
    have hx : 2*Real.pi*(r*v 0+r*v 1) = Real.pi := by
      rw [← mul_add]
      dsimp [r]
      field_simp
    rw [layerExampleProfile_torusProjection,layerExampleProfile_torusProjection] at he
    norm_num [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv₂,hx,Real.cos_pi,Real.cos_zero] at he
  have hv₀ : v 0 ≠ 0 := by
    intro h
    exact hv₁ (by linarith)
  let x : Phase := ![0,0,1/4]
  let r : ℝ := 1/(4*v 0)
  have he := hα x r
  have hx₀ : (x+r • v) 0 = 1/4 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,x,Matrix.cons_val_zero,zero_add,r]
    field_simp
  have hx₁ : (x+r • v) 0+(x+r • v) 1 = 0 := by
    have h0 : x 0 = 0 := rfl
    have h1 : x 1 = 0 := rfl
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h0,h1,zero_add,← mul_add,hs,mul_zero]
  have hx₂ : (x+r • v) 2 = 1/4 := by
    have h2 : x 2 = 1/4 := rfl
    simp [Pi.add_apply,smul_eq_mul,h2,hv₂]
  have h0 : x 0 = 0 := rfl
  have h1 : x 1 = 0 := rfl
  have h2 : x 2 = 1/4 := rfl
  rw [layerExampleProfile_torusProjection,layerExampleProfile_torusProjection,hx₁,hx₂,hx₀,h0,h1,h2] at he
  norm_num [show 2*Real.pi*(1/4) = Real.pi/2 by ring,
    show 4*Real.pi*(1/4) = Real.pi by ring,Real.cos_zero,Real.sin_pi_div_two,Real.cos_pi] at he
  exact hε (by linarith only [he])

/-- In its original axial direction the example has a genuine second
harmonic, so the direct first-harmonic representation fails. -/
theorem layerExampleProfile_not_firstHarmonic {ε : ℝ} (hε : ε ≠ 0)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β) :
    layerExampleProfile ε ≠ firstHarmonicProfile a β := by
  intro h
  let n := layerExampleLayerMode+layerExampleSecondMode
  have hn : n 0 = 2 := rfl
  have hzero := firstHarmonicProfile_fourier_support a ha β hβ n
    (by rw [hn]; norm_num) (by rw [hn]; norm_num) (by rw [hn]; norm_num)
  rw [← h] at hzero
  change mFourierCoeff (fun x => (layerExampleProfile ε x : ℂ)) n = 0 at hzero
  have hcoeff : fieldFourierCoeff (layerExampleField ε) n 0 0 = 0 := by
    unfold fieldFourierCoeff
    simp only [layerExampleField_eq,Matrix.diagonal_apply_eq,Matrix.cons_val_zero]
    exact hzero
  rw [layerExampleField_secondMode_coefficient] at hcoeff
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε)
    (div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num))) hcoeff

/-- Contrast 99 is strictly above the source e⁴ comparison threshold. -/
theorem layerExample_contrast_exceeds_antiperiodic_threshold : Real.exp 4 < (99 : ℝ) := by
  have he : Real.exp 4 = Real.exp 1^4 := by
    simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 4
  rw [he]
  calc
    _ < (3 : ℝ)^4 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide)
    _ < _ := by norm_num

/-- The scalar antiperiodic comparison ratio at the literal slice
contrast exceeds one at every positive height. -/
theorem layerExample_antiperiodic_scalar_ratio_gt_one (τ : ℝ) (hτ : 0 < τ) :
    1 < (Real.pi^2+τ^2)/(2*Real.pi*τ)*(Real.log 99/4) := by
  have hl := Real.log_lt_log (Real.exp_pos 4) layerExample_contrast_exceeds_antiperiodic_threshold
  rw [Real.log_exp] at hl
  have hlog : 1 < Real.log 99/4 := by linarith
  have hfac : 1 ≤ (Real.pi^2+τ^2)/(2*Real.pi*τ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi*τ)).mpr
    nlinarith only [sq_nonneg (Real.pi-τ)]
  exact hlog.trans_le (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (by linarith : 0 ≤ Real.log 99/4))

end PeriodicAcoustic.Class36

