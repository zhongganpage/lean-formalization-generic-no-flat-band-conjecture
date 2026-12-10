import PeriodicAcoustic.Class40LocalScaleExceptions
import PeriodicAcoustic.Class36LayeredExample

/-! The fixed-scale finite Fourier benchmark with a second axial harmonic
reference and a perturbation at the first axial harmonic. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class40

open Class31 Class35 Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace
local instance exampleCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def benchmarkFirstMode : Index := ![1,2,0]
def benchmarkSecondMode : Index := ![2,1,0]
def benchmarkLayerMode : Index := ![0,0,1]

/-- The periodic axial profile in Class 40. -/
def benchmarkProfile (ε : ℝ) (x : Cell) : ℝ :=
  (2+(1/2)*(mFourier benchmarkLayerMode x).re)*
    (1+(49/50)*(mFourier benchmarkSecondMode x).re) +
      ε*(mFourier benchmarkFirstMode x).re

def benchmarkField (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) : Field :=
  stationaryField (benchmarkProfile ε) (fun _ => G) 0

private theorem benchmark_fourier_lift (n : Index) (x : Phase) :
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

/-- Exact agreement with the real cosine formula in the source. -/
theorem benchmarkProfile_lift (ε : ℝ) (x : Phase) :
    benchmarkProfile ε (torusProjection x) =
      (2+(1/2)*Real.cos (2*Real.pi*x 2))*
        (1+(49/50)*Real.cos (2*Real.pi*(2*x 0+x 1)))+
        ε*Real.cos (2*Real.pi*(x 0+2*x 1)) := by
  simp only [benchmarkProfile,benchmark_fourier_lift,Complex.exp_ofReal_mul_I_re,
    benchmarkFirstMode,benchmarkSecondMode,benchmarkLayerMode,Fin.sum_univ_three]
  have hv (a b c : ℤ) : (![a,b,c] : Index) 2 = c := rfl
  norm_num [hv]

theorem benchmarkProfile_floor (ε : ℝ) (x : Cell) : (3/100 : ℝ)-|ε| ≤ benchmarkProfile ε x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [benchmarkProfile_lift]
  have hl : (3/2 : ℝ) ≤ 2+(1/2)*Real.cos (2*Real.pi*y 2) := by
    linarith only [Real.neg_one_le_cos (2*Real.pi*y 2)]
  have ha : (1/50 : ℝ) ≤ 1+(49/50)*Real.cos (2*Real.pi*(2*y 0+y 1)) := by
    linarith only [Real.neg_one_le_cos (2*Real.pi*(2*y 0+y 1))]
  have hp := mul_le_mul hl ha (by norm_num : 0 ≤ (1/50 : ℝ)) (by positivity [hl] :
      0 ≤ 2+(1/2)*Real.cos (2*Real.pi*y 2))
  have hε' : |ε*Real.cos (2*Real.pi*(y 0+2*y 1))| ≤ |ε| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩) (abs_nonneg _)).trans_eq (mul_one _)
  linarith only [hp,(abs_le.mp hε').1]

theorem benchmarkProfile_smooth (ε : ℝ) :
    SmoothPeriodicScalar (fun x => (benchmarkProfile ε x : ℂ)) := by
  have x₀ : ContDiff ℝ ∞ (fun x : Phase => x 0) := contDiff_apply ℝ ℝ 0
  have x₁ : ContDiff ℝ ∞ (fun x : Phase => x 1) := contDiff_apply ℝ ℝ 1
  have x₂ : ContDiff ℝ ∞ (fun x : Phase => x 2) := contDiff_apply ℝ ℝ 2
  have h₀ := Real.contDiff_cos.comp (contDiff_const.mul x₂ : ContDiff ℝ ∞ (fun x : Phase => (2*Real.pi)*x 2))
  have h₁ := Real.contDiff_cos.comp (contDiff_const.mul ((contDiff_const.mul x₀ :
    ContDiff ℝ ∞ (fun x : Phase => 2*x 0)).add x₁) : ContDiff ℝ ∞ (fun x : Phase => 2*Real.pi*(2*x 0+x 1)))
  have h₂ := Real.contDiff_cos.comp (contDiff_const.mul (x₀.add (contDiff_const.mul x₁ :
    ContDiff ℝ ∞ (fun x : Phase => 2*x 1))) : ContDiff ℝ ∞ (fun x : Phase => 2*Real.pi*(x 0+2*x 1)))
  change ContDiff ℝ ∞ (fun x : Phase => (benchmarkProfile ε (torusProjection x) : ℂ))
  simp_rw [benchmarkProfile_lift]
  exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.add (contDiff_const.mul h₀)).mul
    (contDiff_const.add (contDiff_const.mul h₁))).add (contDiff_const.mul h₂))

theorem benchmarkProfile_finiteRealFourier (ε : ℝ) : FiniteRealFourier (benchmarkProfile ε) :=
  (((FiniteRealFourier.const 2).add ((FiniteRealFourier.const (1/2)).mul
      (FiniteRealFourier.cosMode benchmarkLayerMode))).mul
    ((FiniteRealFourier.const 1).add ((FiniteRealFourier.const (49/50)).mul
      (FiniteRealFourier.cosMode benchmarkSecondMode)))).add
    ((FiniteRealFourier.const ε).mul (FiniteRealFourier.cosMode benchmarkFirstMode))

private theorem benchmarkField_axial (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (x : Cell) :
    benchmarkField G ε x 0 0 = benchmarkProfile ε x := by
  simp [benchmarkField,stationaryField,horizontalLift]

/-- Every entry of the physical matrix has finite Fourier support. -/
theorem benchmarkField_finiteRealFourier (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => benchmarkField G ε x i j) := by
  by_cases hij : i = 0 ∧ j = 0
  · have he : (fun x => benchmarkField G ε x i j) = benchmarkProfile ε := by
      rw [hij.1,hij.2]
      exact funext (benchmarkField_axial G ε)
    rw [he]
    exact benchmarkProfile_finiteRealFourier ε
  · simp only [benchmarkField,stationaryField,hij,ite_false,zero_add]
    apply FiniteRealFourier.const

/-- The reference axial contrast is exactly 99 at every transverse point. -/
theorem benchmarkReference_slice_contrast (y₁ y₂ : ℝ) :
    let f : ℝ → ℝ := fun t => benchmarkProfile 0 (torusProjection ![t,y₁,y₂])
    let b : ℝ := 2+(1/2)*Real.cos (2*Real.pi*y₂)
    IsLeast (range f) (b/50) ∧ IsGreatest (range f) (b*(99/50)) ∧ (b*(99/50))/(b/50) = 99 := by
  let f : ℝ → ℝ := fun t => benchmarkProfile 0 (torusProjection ![t,y₁,y₂])
  let b : ℝ := 2+(1/2)*Real.cos (2*Real.pi*y₂)
  change IsLeast (range f) (b/50) ∧ IsGreatest (range f) (b*(99/50)) ∧ (b*(99/50))/(b/50) = 99
  have hb : 0 < b := by dsimp [b]; linarith only [Real.neg_one_le_cos (2*Real.pi*y₂)]
  have he (t : ℝ) : f t = b*(1+(49/50)*Real.cos (2*Real.pi*(2*t+y₁))) := by
    simp [f,b,benchmarkProfile_lift]
  refine ⟨⟨⟨1/4-y₁/2,?_⟩,?_⟩,⟨⟨-y₁/2,?_⟩,?_⟩,?_⟩
  · rw [he,show 2*Real.pi*(2*(1/4-y₁/2)+y₁) = Real.pi by ring,Real.cos_pi]
    ring
  · rintro u ⟨t,rfl⟩
    rw [he]
    show b/50 ≤ _
    have h : (1/50 : ℝ) ≤ 1+(49/50)*Real.cos (2*Real.pi*(2*t+y₁)) := by
      linarith only [Real.neg_one_le_cos (2*Real.pi*(2*t+y₁))]
    rw [show b/50 = b*(1/50) by ring]
    exact mul_le_mul_of_nonneg_left h hb.le
  · rw [he,show 2*Real.pi*(2*(-y₁/2)+y₁) = 0 by ring,Real.cos_zero]
    ring
  · rintro u ⟨t,rfl⟩
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hb.le
    linarith only [Real.cos_le_one (2*Real.pi*(2*t+y₁))]
  · apply (div_eq_iff (div_ne_zero hb.ne' (by norm_num))).mpr
    ring


private def benchmarkEnvelope (y : TransverseCell) : ℝ := 2+(1/2)*(fourier 1 (y 1)).re

private def benchmarkHarmonic (y : TransverseCell) : ℂ :=
  (((49/100 : ℝ)*benchmarkEnvelope y : ℝ) : ℂ)*fourier 1 (y 0)

private theorem benchmarkEnvelope_pos (y : TransverseCell) : 0 < benchmarkEnvelope y := by
  have hz : ‖fourier 1 (y 1)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hz)).1
  change 0 < 2+(1/2)*(fourier 1 (y 1)).re
  linarith only [hRe]

private theorem benchmarkProfile_reference :
    benchmarkProfile 0 = axialHarmonicProfile 2 benchmarkEnvelope benchmarkHarmonic := by
  funext x
  have hl : mFourier benchmarkLayerMode x = fourier 1 (x 2) := by
    simp [mFourier,benchmarkLayerMode,Fin.prod_univ_three]
  have hm : mFourier benchmarkSecondMode x = fourier 2 (x 0)*fourier 1 (x 1) := by
    simp [mFourier,benchmarkSecondMode,Fin.prod_univ_three]
  have hy₀ : transversePoint x 0 = x 1 := rfl
  have hy₁ : transversePoint x 1 = x 2 := rfl
  rw [benchmarkProfile,zero_mul,add_zero,hl,hm,axialHarmonicProfile,benchmarkHarmonic,hy₀,
    show 2+(1/2)*(fourier 1 (x 2)).re = benchmarkEnvelope (transversePoint x) by
      simp only [benchmarkEnvelope,hy₁],
    show (((49/100 : ℝ)*benchmarkEnvelope (transversePoint x) : ℝ) : ℂ) * fourier 1 (x 1) * fourier 2 (x 0) =
      (((49/100 : ℝ)*benchmarkEnvelope (transversePoint x) : ℝ) : ℂ) *
        (fourier 2 (x 0)*fourier 1 (x 1)) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

/-- The unperturbed reference has no flat band by the order-two
single-harmonic theorem at every fixed positive definite constant block. -/
theorem benchmarkReference_noFlatOn_univ
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a : ℝ} (ha : 0 < a)
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v) :
    NoFlatOn (benchmarkField G 0) univ := by
  have hEnv : Continuous benchmarkEnvelope := continuous_const.add
    (continuous_const.mul (Complex.continuous_re.comp ((fourier 1).continuous.comp (continuous_apply 1))))
  have hHarm : Continuous benchmarkHarmonic := (Complex.continuous_ofReal.comp
    (continuous_const.mul hEnv)).mul ((fourier 1).continuous.comp (continuous_apply 0))
  have hContrast (y : TransverseCell) : 2*‖benchmarkHarmonic y‖ < benchmarkEnvelope y := by
    have hz : ‖fourier 1 (y 0)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    rw [benchmarkHarmonic,norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by
      have h := benchmarkEnvelope_pos y
      positivity)]
    linarith only [benchmarkEnvelope_pos y]
  unfold benchmarkField
  rw [benchmarkProfile_reference]
  simpa only [Nat.cast_ofNat] using stationaryAxialHarmonic_noFlatOn_of_transverse_omission
    2 (by decide) benchmarkEnvelope hEnv benchmarkHarmonic hHarm hContrast (fun _ => G)
    (fun _ _ => continuous_const) (fun _ => hGsym) (constantTransverse_pointwisePositive G ha hG)
    0 univ (fun E _ => constantTransverse_exists_omission_of_posDef G hGsym
      (constantTransverse_pointwisePositive G ha hG 0) E)

private theorem closedSlope_zero_eq_stationary (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    closedSlopeField α G 0 0 = stationaryField α G 0 := by
  funext x i j
  have h (j : Fin 3) : realCoordinateDeriv j (0 : Cell → ℝ) x = 0 := by simp [realCoordinateDeriv]
  simp only [closedSlopeField,h,Pi.zero_apply,add_zero]
  rfl

/-- The literal perturbation inherits stability once the reference has a
uniform high-energy exclusion under four-derivative errors. -/
theorem benchmarkField_allEnergy_small_of_uniform_highEnergy
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a : ℝ} (ha : 0 < a)
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v)
    (hhigh : ∃ δ > 0, ∃ M : ℝ, ∀ r : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (r x : ℂ)) → AxialDerivativesBounded 4 δ r →
      NoFlatOn (stationaryField (benchmarkProfile 0+r) (fun _ => G) 0) (Ioi M)) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → NoFlatOn (benchmarkField G ε) univ := by
  have hα : Continuous (benchmarkProfile 0) := Complex.continuous_re.comp (benchmarkProfile_smooth 0).continuous
  have hPos (x : Cell) : 0 < benchmarkProfile 0 x := by
    have hf := benchmarkProfile_floor 0 x
    norm_num at hf
    exact (by norm_num : (0 : ℝ) < 3/100).trans_le hf
  have hAnchor := benchmarkReference_noFlatOn_univ G hGsym ha hG
  let C : TransverseCell → Fin 2 → Fin 2 → ℝ := fun _ i j => G i j
  obtain ⟨δ,hδ,hStab⟩ := closedSlopeField_allEnergy_of_uniform_highEnergy (benchmarkProfile 0)
    hα hPos C (fun _ _ => continuous_const)
    (constantTransverse_pointwisePositive G ha hG) 0
    (ψ := 0) (fun _ _ _ => rfl) contDiff_const
    (by rwa [closedSlope_zero_eq_stationary]) (by simp only [closedSlope_zero_eq_stationary]; exact hhigh)
  let w : Cell → ℝ := fun x => (mFourier benchmarkFirstMode x).re
  have hDiff (ε : ℝ) : benchmarkProfile ε = benchmarkProfile 0+(fun x => ε*w x) := by
    funext x
    simp only [benchmarkProfile,w,zero_mul,add_zero,Pi.add_apply]
  have hw : SmoothPeriodicScalar (fun x => (w x : ℂ)) := by
    have h := (benchmarkProfile_smooth 1).sub (benchmarkProfile_smooth 0)
    change SmoothPeriodicScalar (fun x => (benchmarkProfile 1 x : ℂ)-(benchmarkProfile 0 x : ℂ)) at h
    have he (x : Cell) : (benchmarkProfile 1 x : ℂ)-(benchmarkProfile 0 x : ℂ) = (w x : ℂ) := by
      simp only [hDiff 1,Pi.add_apply,one_mul,Complex.ofReal_add,add_sub_cancel_left]
    simpa only [he] using h
  obtain ⟨B,hB,hBd⟩ := exists_axialDerivativesBounded_of_smooth hw 4
  refine ⟨δ/(B+1),div_pos hδ (by positivity),fun ε hε => ?_⟩
  have hBound : |ε| * B ≤ δ := calc
    _ ≤ |ε| * (B+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ ≤ δ := (le_div_iff₀ (by positivity : 0 < B+1)).mp hε
  have hs : SmoothPeriodicScalar (fun x => ((ε*w x : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_mul]
    exact contDiff_const.mul hw
  have h := hStab (fun x => ε*w x) hs (fun n hn x =>
    ((axialDerivativesBounded_const_mul hBd ε) n hn x).trans hBound)
  rwa [closedSlope_zero_eq_stationary, ← hDiff] at h

end PeriodicAcoustic.Class40



