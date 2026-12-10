import PeriodicAcoustic.Class38BridgeSliceEntries
import PeriodicAcoustic.Class31OpticalFourier

/-! The frozen Class 48 coefficient and its exact degree-two physical
axial-slice Fourier envelope. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic.Class48

open Class31 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A stationary transverse profile with the first two axial harmonics. -/
def twoHarmonicProfile (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ) (x : Cell) : ℝ :=
  a (transversePoint x)+2*((β₁ (transversePoint x)*fourier 1 (x 0) +
    β₂ (transversePoint x)*fourier 2 (x 0))).re

theorem twoHarmonicProfile_continuous (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ)
    (ha : Continuous a) (h₁ : Continuous β₁) (h₂ : Continuous β₂) :
    Continuous (twoHarmonicProfile a β₁ β₂) := by
  have hY : Continuous transversePoint := continuous_pi fun i => continuous_apply i.succ
  exact (ha.comp hY).add (continuous_const.mul (Complex.continuous_re.comp
    (((h₁.comp hY).mul ((fourier 1).continuous.comp (continuous_apply 0))).add
      ((h₂.comp hY).mul ((fourier 2).continuous.comp (continuous_apply 0))))))

private theorem axialCirclePoint_transverse (t : UnitAddCircle) (y : TransverseCell) :
    transversePoint (axialCirclePoint t y) = y := by
  funext i
  fin_cases i <;> rfl

private theorem integral_fourier_pair (n j : ℤ) (b : ℂ) :
    (∫ t : UnitAddCircle, fourier (-n) t * (b*fourier j t) ∂AddCircle.haarAddCircle) =
      if n = j then b else 0 := by
  have he (t : UnitAddCircle) : fourier (-n) t*(b*fourier j t) =
      (fourier (-n) t*fourier j t)*b := by ring
  simp_rw [he]
  rw [integral_mul_const]
  have hcoeff := congrFun (fourierCoeff_fourier (T := 1) j) n
  have hInt : (∫ t : UnitAddCircle, fourier (-n) t*fourier j t ∂AddCircle.haarAddCircle) =
      if n = j then 1 else 0 := by
    simpa only [fourierCoeff,smul_eq_mul,Pi.single_apply] using hcoeff
  rw [hInt]
  split_ifs <;> simp

private theorem integrable_fourier_pair (n j : ℤ) (b : ℂ) :
    Integrable (fun t : UnitAddCircle => fourier (-n) t*(b*fourier j t)) AddCircle.haarAddCircle :=
  (((fourier (-n)).continuous).mul ((fourier j).continuous.const_mul b)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The physical axial slice has exactly its prescribed five Fourier
coefficients, with no transverse regularity needed for this identity. -/
theorem axialSliceFourierCoeff_twoHarmonicProfile
    (a : TransverseCell → ℝ) (β₁ β₂ : TransverseCell → ℂ) (y : TransverseCell) (n : ℤ) :
    axialSliceFourierCoeff (twoHarmonicProfile a β₁ β₂) y n =
      (if n = 0 then (a y:ℂ) else 0)+(if n = 1 then β₁ y else 0)+
      (if n = -1 then conj (β₁ y) else 0)+(if n = 2 then β₂ y else 0)+
      (if n = -2 then conj (β₂ y) else 0) := by
  have hProfile (t : UnitAddCircle) :
      (twoHarmonicProfile a β₁ β₂ (axialCirclePoint t y):ℂ) =
        (a y:ℂ)*fourier 0 t+β₁ y*fourier 1 t+conj (β₁ y)*fourier (-1) t+
          β₂ y*fourier 2 t+conj (β₂ y)*fourier (-2) t := by
    have ht : axialCirclePoint t y 0 = t := rfl
    simp only [twoHarmonicProfile,axialCirclePoint_transverse,ht,Complex.ofReal_add,
      Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_eq_add_conj,map_add,map_mul,
      fourier_zero,fourier_neg]
    ring
  unfold axialSliceFourierCoeff fourierCoeff
  simp_rw [smul_eq_mul,hProfile,mul_add]
  let F (m : ℤ) (b : ℂ) (t : UnitAddCircle) := fourier (-n) t*(b*fourier m t)
  change (∫ t, (F 0 (a y)+F 1 (β₁ y)+F (-1) (conj (β₁ y))+
      F 2 (β₂ y)+F (-2) (conj (β₂ y))) t ∂AddCircle.haarAddCircle) = _
  have hf (m : ℤ) (b : ℂ) : Integrable (F m b) AddCircle.haarAddCircle :=
    integrable_fourier_pair n m b
  let h0 := hf 0 (a y)
  let h1 := hf 1 (β₁ y)
  let h₁ := hf (-1) (conj (β₁ y))
  let h2 := hf 2 (β₂ y)
  let h₂ := hf (-2) (conj (β₂ y))
  have hAdd (f g : UnitAddCircle → ℂ) (hf : Integrable f AddCircle.haarAddCircle)
      (hg : Integrable g AddCircle.haarAddCircle) :
      (∫ t, f t+g t ∂AddCircle.haarAddCircle) =
      (∫ t, f t ∂AddCircle.haarAddCircle)+(∫ t, g t ∂AddCircle.haarAddCircle) := integral_add hf hg
  simp only [Pi.add_apply]
  have A₀ := hAdd _ _ h0 h1
  have A₁ := hAdd _ _ (h0.add h1) h₁
  have A₂ := hAdd _ _ ((h0.add h1).add h₁) h2
  have A₃ := hAdd _ _ (((h0.add h1).add h₁).add h2) h₂
  simp only [Pi.add_apply] at A₀ A₁ A₂ A₃
  rw [A₃,A₂,A₁,A₀]
  simp only [F,integral_fourier_pair]

/-- The frozen zero-th axial coefficient from the assessment. -/
def frozenMean (y : TransverseCell) : ℝ := 1+(1/20)*(fourier 1 (y 0+y 1)).re

/-- The frozen first and second axial coefficients. -/
def frozenFirst (y : TransverseCell) : ℂ :=
  (1/8:ℂ)*fourier 1 (y 0)-(Complex.I/10)*fourier 1 (y 0+y 1)

def frozenSecond (y : TransverseCell) : ℂ := (11/50:ℂ)*fourier 1 (y 1)

/-- The frozen physical axial profile in the original marking. -/
def frozenProfile : Cell → ℝ := twoHarmonicProfile frozenMean frozenFirst frozenSecond

/-- The original transverse conductivity is the identity. -/
def frozenField : Field := stationaryField frozenProfile (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0

private theorem norm_fourier_eq_one (n : ℤ) (t : UnitAddCircle) : ‖(fourier n t : ℂ)‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

theorem frozenMean_lower (y : TransverseCell) : (19/20:ℝ) ≤ frozenMean y := by
  have h := Complex.abs_re_le_norm (fourier 1 (y 0+y 1))
  rw [norm_fourier_eq_one] at h
  unfold frozenMean
  linarith only [(abs_le.mp h).1]

theorem frozenFirst_norm_le (y : TransverseCell) : ‖frozenFirst y‖ ≤ (9/40:ℝ) := by
  unfold frozenFirst
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_fourier_eq_one,norm_fourier_eq_one,mul_one,mul_one,
    norm_div,norm_div,norm_one,Complex.norm_I]
  norm_num

theorem frozenSecond_norm (y : TransverseCell) : ‖frozenSecond y‖ = (11/50:ℝ) := by
  unfold frozenSecond
  rw [norm_mul,norm_fourier_eq_one,mul_one,norm_div]
  norm_num

/-- The original profile is positive with its quoted explicit floor. -/
theorem frozenProfile_floor (x : Cell) : (3/50:ℝ) ≤ frozenProfile x := by
  let y := transversePoint x
  let u := frozenFirst y*fourier 1 (x 0)+frozenSecond y*fourier 2 (x 0)
  have hNorm : ‖u‖ ≤ (9/40:ℝ)+11/50 := by
    dsimp only [u]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_fourier_eq_one,norm_fourier_eq_one,mul_one,mul_one]
    exact add_le_add (frozenFirst_norm_le y) (frozenSecond_norm y).le
  have hRe := (abs_le.mp ((Complex.abs_re_le_norm u).trans hNorm)).1
  change (3/50:ℝ) ≤ frozenMean y+2*u.re
  linarith only [frozenMean_lower y,hRe]

private theorem fourier_add_point (u v : UnitAddCircle) :
    (fourier 1 (u+v):ℂ) = fourier 1 u*fourier 1 v := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

/-- Exact agreement with the four nonconstant modes in the frozen
profile, in the original real marking. -/
theorem frozenProfile_eq_modes (x : Cell) :
    frozenProfile x = 1+(1/20)*(mFourier (![0,1,1] : Index) x).re+
      (1/4)*(mFourier (![1,1,0] : Index) x).re+
      (1/5)*(mFourier (![1,1,1] : Index) x).im+
      (11/25)*(mFourier (![2,0,1] : Index) x).re := by
  have hMean : (fourier 1 ((transversePoint x) 0+(transversePoint x) 1):ℂ) =
      mFourier (![0,1,1] : Index) x := by
    rw [fourier_add_point]
    simp [transversePoint,mFourier,Fin.prod_univ_three]
  have hFirst : frozenFirst (transversePoint x)*fourier 1 (x 0) =
      (1/8:ℂ)*mFourier (![1,1,0] : Index) x-(Complex.I/10)*mFourier (![1,1,1] : Index) x := by
    unfold frozenFirst
    rw [fourier_add_point]
    simp [transversePoint,mFourier,Fin.prod_univ_three]
    ring
  have hSecond : frozenSecond (transversePoint x)*fourier 2 (x 0) =
      (11/50:ℂ)*mFourier (![2,0,1] : Index) x := by
    simp [frozenSecond,transversePoint,mFourier,Fin.prod_univ_three]
    ring
  rw [frozenProfile,twoHarmonicProfile,hFirst,hSecond,frozenMean,hMean]
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.div_re,Complex.div_im]
  norm_num [Complex.normSq_apply]
  ring

theorem frozenProfile_finiteRealFourier : FiniteRealFourier frozenProfile := by
  have he : frozenProfile = fun x => 1+(1/20)*(mFourier (![0,1,1] : Index) x).re+
      (1/4)*(mFourier (![1,1,0] : Index) x).re+
      (1/5)*(mFourier (![1,1,1] : Index) x).im+
      (11/25)*(mFourier (![2,0,1] : Index) x).re := funext frozenProfile_eq_modes
  rw [he]
  exact ((((FiniteRealFourier.const 1).add ((FiniteRealFourier.const (1/20)).mul
    (FiniteRealFourier.cosMode _))).add ((FiniteRealFourier.const (1/4)).mul
    (FiniteRealFourier.cosMode _))).add ((FiniteRealFourier.const (1/5)).mul
    (FiniteRealFourier.sinMode _))).add ((FiniteRealFourier.const (11/25)).mul
    (FiniteRealFourier.cosMode _))

/-- The exact axial Fourier envelope needed by the degree-two comparison. -/
theorem frozenProfile_axialSlice_fourier_caps (y : TransverseCell) (n : ℤ) :
    ((19/20:ℝ) ≤ (axialSliceFourierCoeff frozenProfile y 0).re) ∧
    (|n| = 1 → ‖axialSliceFourierCoeff frozenProfile y n‖ ≤ (9/40:ℝ)) ∧
    (|n| = 2 → ‖axialSliceFourierCoeff frozenProfile y n‖ ≤ (11/50:ℝ)) ∧
    (2 < |n| → axialSliceFourierCoeff frozenProfile y n = 0) := by
  unfold frozenProfile
  simp only [axialSliceFourierCoeff_twoHarmonicProfile]
  refine ⟨by simpa using frozenMean_lower y,?_,?_,?_⟩
  · intro hn
    rcases abs_eq (by decide : (0:ℤ) ≤ 1) |>.mp hn with hn | hn
    · subst n; simpa using frozenFirst_norm_le y
    · subst n; simpa using frozenFirst_norm_le y
  · intro hn
    rcases abs_eq (by decide : (0:ℤ) ≤ 2) |>.mp hn with hn | hn
    · subst n; simpa using (frozenSecond_norm y).le
    · subst n; simpa using (frozenSecond_norm y).le
  · intro hn
    have h0 : n ≠ 0 := by rintro rfl; norm_num at hn
    have h1 : n ≠ 1 := by rintro rfl; norm_num at hn
    have h₁ : n ≠ -1 := by rintro rfl; norm_num at hn
    have h2 : n ≠ 2 := by rintro rfl; norm_num at hn
    have h₂ : n ≠ -2 := by rintro rfl; norm_num at hn
    simp only [ite_eq_right h0,ite_eq_right h1,ite_eq_right h₁,ite_eq_right h2,ite_eq_right h₂,add_zero]

end PeriodicAcoustic.Class48
