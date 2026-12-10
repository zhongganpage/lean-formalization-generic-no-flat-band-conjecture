import PeriodicAcoustic.Class40BenchmarkNoFlat
import PeriodicAcoustic.Class42ClosedGeometryWinding

/-! The literal large modulation of the fixed Class 40 benchmark. -/

noncomputable section

open Filter Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class42

open Class31 Class35 Class37 Class40 Class41 Class43

attribute [local instance] circleHaarMeasureSpace
local instance BenchmarkWindingCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def benchmarkWindingMode (N : ℕ) : Index := ![3,(N:ℤ),0]

/-- The marked Class 40 profile multiplied by the traveling cosine. -/
def benchmarkWindingProfile (ε γ : ℝ) (N : ℕ) (x : Cell) : ℝ :=
  benchmarkProfile ε x * (1+γ*(mFourier (benchmarkWindingMode N) x).re)

def benchmarkWindingField (G : Matrix (Fin 2) (Fin 2) ℝ) (ε γ : ℝ) (N : ℕ) : Field :=
  stationaryField (benchmarkWindingProfile ε γ N) (fun _ => G) 0

/-- The single fast frequency is supported in the first transverse
coordinate, with a fixed third axial harmonic in the slow carrier. -/
def benchmarkWindingPerturbation (ε γ : ℝ) (x : TransverseFastCell) : ℝ :=
  γ*benchmarkProfile ε (x ∘ Sum.inr) *
    (fourier 1 (x (Sum.inl 0))*fourier 3 (x (Sum.inr 0))).re

private theorem fourierPair_re_on_lift (n m : ℤ) (s t : ℝ) :
    (fourier n (s : UnitAddCircle)*fourier m (t : UnitAddCircle)).re =
      Real.cos (2*Real.pi*((n:ℝ)*s+(m:ℝ)*t)) := by
  rw [fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
  simp only [Complex.ofReal_one,div_one]
  rw [show 2*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(s:ℂ) +
    2*(Real.pi:ℂ)*Complex.I*(m:ℂ)*(t:ℂ) =
      ((2*Real.pi*((n:ℝ)*s+(m:ℝ)*t) : ℝ):ℂ)*Complex.I from by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private theorem benchmarkWindingMode_factor (N : ℕ) (x : Cell) :
    mFourier (benchmarkWindingMode N) x = fourier (N:ℤ) (x 1)*fourier 3 (x 0) := by
  simp [mFourier,benchmarkWindingMode,Fin.prod_univ_three,mul_comm]

private theorem benchmarkWindingMode_re_lift (N : ℕ) (x : Phase) :
    (mFourier (benchmarkWindingMode N) (torusProjection x)).re =
      Real.cos (2*Real.pi*(3*x 0+(N:ℝ)*x 1)) := by
  rw [benchmarkWindingMode_factor]
  change (fourier (N:ℤ) (x 1 : UnitAddCircle)*fourier 3 (x 0 : UnitAddCircle)).re = _
  rw [fourierPair_re_on_lift]
  push_cast
  rw [add_comm]

/-- Exact agreement with the specified cosine in the original marking. -/
theorem benchmarkWindingProfile_lift (ε γ : ℝ) (N : ℕ) (x : Phase) :
    benchmarkWindingProfile ε γ N (torusProjection x) =
      benchmarkProfile ε (torusProjection x) * (1+γ*Real.cos (2*Real.pi*(3*x 0+(N:ℝ)*x 1))) := by
  simp only [benchmarkWindingProfile,benchmarkWindingMode_re_lift]

/-- The literal product is exactly the reference plus the wound
zero-mean perturbation. -/
theorem benchmarkWindingProfile_eq_winding (ε γ : ℝ) (N : ℕ) (x : Cell) :
    benchmarkWindingProfile ε γ N x =
      benchmarkProfile ε x + benchmarkWindingPerturbation ε γ
        (transverseFastPoint x (N • transversePoint x)) := by
  let n : Fin 4 → ℤ := ![1,3,0,0]
  have hi : windingCharacterIndex N n = benchmarkWindingMode N := by
    funext j
    fin_cases j <;> simp [windingCharacterIndex,benchmarkWindingMode,n,Pi.add_apply]
  have hslow : (fun j : Fin 3 => n j.succ) = ![3,0,0] := by
    funext j
    fin_cases j <;> rfl
  have hf := mFourier_fastWinding N n x
  rw [hi,mFourier_fastCirclePoint,hslow] at hf
  have hm : mFourier (![3,0,0] : Index) x = fourier 3 (x 0) := by
    simp [mFourier,Fin.prod_univ_three]
  rw [hm,show n 0 = 1 from rfl] at hf
  change benchmarkProfile ε x*(1+γ*(mFourier (benchmarkWindingMode N) x).re) =
    benchmarkProfile ε x+γ*benchmarkProfile ε x*(fourier 1 (N • x 1)*fourier 3 (x 0)).re
  rw [hf]
  ring

theorem benchmarkWindingPerturbation_smooth (ε γ : ℝ) :
    ContDiff ℝ ∞ (benchmarkWindingPerturbation ε γ ∘ transverseFastProjection) := by
  have ha : ContDiff ℝ ∞ (fun z : Phase => benchmarkProfile ε (torusProjection z)) :=
    Complex.reCLM.contDiff.comp (benchmarkProfile_smooth ε)
  have hs : ContDiff ℝ ∞ (fun z : (Fin 2 ⊕ Fin 3) → ℝ => benchmarkProfile ε
      (torusProjection (z ∘ Sum.inr))) :=
    ha.comp (contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (Sum.inr j))
  have hc : ContDiff ℝ ∞ (fun z : (Fin 2 ⊕ Fin 3) → ℝ =>
      Real.cos (2*Real.pi*(3*z (Sum.inr 0)+z (Sum.inl 0)))) :=
    Real.contDiff_cos.comp (contDiff_const.mul
      ((contDiff_const.mul (contDiff_apply ℝ ℝ (Sum.inr 0))).add (contDiff_apply ℝ ℝ (Sum.inl 0))))
  change ContDiff ℝ ∞ (fun z : (Fin 2 ⊕ Fin 3) → ℝ =>
    γ*benchmarkProfile ε (torusProjection (z ∘ Sum.inr)) *
      (fourier 1 (z (Sum.inl 0) : UnitAddCircle)*fourier 3 (z (Sum.inr 0) : UnitAddCircle)).re)
  simp_rw [fourierPair_re_on_lift]
  simpa only [Int.cast_one,Int.cast_ofNat,one_mul,add_comm] using (contDiff_const.mul hs).mul hc

theorem benchmarkWindingPerturbation_fastMeanZero (ε γ : ℝ) (x : Cell) :
    (∫ u : TransverseCell, benchmarkWindingPerturbation ε γ (transverseFastPoint x u)) = 0 := by
  let j : TransverseIndex := ![1,0]
  have hj : j ≠ 0 := by intro hj; have h := congrFun hj 0; simp [j] at h
  have hjf : (fun u : TransverseCell => fourier 1 (u 0)) = mFourier j := by
    funext u
    simp [j,mFourier,Fin.prod_univ_two]
  have hjI : (∫ u : TransverseCell, mFourier j u) = 0 := by
    have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 j
    simpa only [ContinuousMap.inner_toLp,mFourierLp,← mFourier_neg,neg_zero,mFourier_zero,
      ContinuousMap.one_apply,map_one,mul_one,one_mul,ite_eq_right (Ne.symm hj)] using h
  let c := fourier 3 (x 0)
  let f (u : TransverseCell) := fourier 1 (u 0)*c
  have hfc : Continuous f :=
    ((fourier (T := 1) 1).continuous.comp (continuous_apply (0 : Fin 2))).mul continuous_const
  have hfi : Integrable f volume := hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt : (∫ u, f u) = 0 := by
    change (∫ u : TransverseCell, fourier 1 (u 0)*c) = 0
    rw [integral_mul_const,hjf,hjI,zero_mul]
  have hre : (∫ u : TransverseCell, (f u).re) = (∫ u : TransverseCell, f u).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hfi
  change (∫ u : TransverseCell, (γ*benchmarkProfile ε x)*(f u).re) = 0
  rw [integral_const_mul,hre,hInt,Complex.zero_re,mul_zero]

/-- The pointwise floor is uniform in the winding degree, even for
amplitudes approaching one. -/
theorem benchmarkWindingProfile_floor {ε γ : ℝ} (hε : |ε| < 3/100)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (N : ℕ) (x : Cell) :
    (3/100-|ε|)*(1-γ) ≤ benchmarkWindingProfile ε γ N x := by
  obtain ⟨z,rfl⟩ := torusProjection_quotient.surjective x
  rw [benchmarkWindingProfile_lift]
  have hγcos := mul_le_mul_of_nonneg_left
    (Real.neg_one_le_cos (2*Real.pi*(3*z 0+(N:ℝ)*z 1))) hγ
  apply mul_le_mul (benchmarkProfile_floor ε (torusProjection z))
  · linarith only [hγcos]
  · linarith only [hγ']
  · exact (sub_nonneg.mpr hε.le).trans (benchmarkProfile_floor ε (torusProjection z))

theorem benchmarkWindingField_finiteRealFourier (G : Matrix (Fin 2) (Fin 2) ℝ)
    (ε γ : ℝ) (N : ℕ) (i j : Fin 3) :
    FiniteRealFourier (fun x => benchmarkWindingField G ε γ N x i j) := by
  by_cases hij : i = 0 ∧ j = 0
  · have he : (fun x => benchmarkWindingField G ε γ N x i j) = benchmarkWindingProfile ε γ N := by
      rw [hij.1,hij.2]
      funext x
      simp [benchmarkWindingField,stationaryField,horizontalLift]
    rw [he]
    exact (benchmarkProfile_finiteRealFourier ε).mul ((FiniteRealFourier.const 1).add
      ((FiniteRealFourier.const γ).mul (FiniteRealFourier.cosMode (benchmarkWindingMode N))))
  · simp only [benchmarkWindingField,stationaryField,hij,ite_false,zero_add]
    exact FiniteRealFourier.const _

private theorem benchmark_zeroSlope_eq (α : Cell → ℝ)
    (G : Matrix (Fin 2) (Fin 2) ℝ) :
    closedSlopeField α (fun _ => G) 0 (fun _ => 0) = stationaryField α (fun _ => G) 0 := by
  funext x
  simp [closedSlopeField,realCoordinateDeriv]
  rfl

set_option maxHeartbeats 1400000 in
/-- A fixed positive Class 40 benchmark at a no-flat amplitude retains
all-energy omission after the literal rapid modulation. -/
theorem eventually_benchmarkWindingField_noFlatOn
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a ε γ : ℝ} (ha : 0 < a)
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v)
    (hε : |ε| < 3/100) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hBase : NoFlatOn (benchmarkField G ε) univ) :
    ∀ᶠ N : ℕ in atTop, NoFlatOn (benchmarkWindingField G ε γ N) univ := by
  let η : Fin 2 → TransverseCell → ℝ := fun _ _ => 0
  have hId : transverseDisplacementLift η = id := by
    funext y j
    simp [η,transverseDisplacementLift]
  have hLeft : LeftInverse (transverseDisplacementLift η) (transverseDisplacementLift η) := by
    rw [hId]
    exact fun _ => rfl
  have hChart (y : TransverseCell) (i j : Fin 2) :
      (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G p r *
        transverseDisplacementMatrix η y j r) = G i j := by
    fin_cases i <;> fin_cases j <;> simp [η,transverseDisplacementMatrix]
  have hPos (_ : TransverseCell) (v : TransversePhase) (hv : v ≠ 0) :
      0 < ∑ i, ∑ j, G i j*(v i*v j) := by
    have hSq : 0 < v 0^2+v 1^2 := by
      by_cases h₀ : v 0 = 0
      · have h₁ : v 1 ≠ 0 := by
          intro h₁
          apply hv
          funext i
          fin_cases i <;> assumption
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)
    exact (mul_pos ha hSq).trans_le (hG v)
  have hα (x : Cell) : 0 < benchmarkProfile ε x :=
    (sub_pos.mpr hε).trans_le (benchmarkProfile_floor ε x)
  let floor := (3/100-|ε|)*(1-γ)
  have hFloor : 0 < floor := mul_pos (sub_pos.mpr hε) (sub_pos.mpr hγ')
  have hRef : NoFlatOn (closedSlopeField (benchmarkProfile ε) (fun _ => G) 0 (fun _ => 0)) univ :=
    (benchmark_zeroSlope_eq (benchmarkProfile ε) G) ▸ hBase
  have hWind := eventually_noFlatOn_closed_chart_winding_of_smooth_geometry
    η η (fun _ => contDiff_const) (fun _ => contDiff_const) hLeft hLeft
    (fun _ => G) (fun _ _ => contDiff_const) (fun _ => hGsym) hPos G hGsym hChart ha hG
    0 (fun _ _ _ => rfl) contDiff_const (benchmarkProfile ε) (benchmarkProfile_smooth ε) hα
    (benchmarkWindingPerturbation ε γ) (benchmarkWindingPerturbation_smooth ε γ)
    (benchmarkWindingPerturbation_fastMeanZero ε γ) hFloor
    (Eventually.of_forall fun N x => by
      rw [← benchmarkWindingProfile_eq_winding]
      exact benchmarkWindingProfile_floor hε hγ hγ' N x) hRef
  filter_upwards [hWind] with N hN
  simpa only [benchmark_zeroSlope_eq,benchmarkWindingField,← benchmarkWindingProfile_eq_winding]
    using hN

/-- Fix a genuinely coupled degree-two reference with nonzero first
axial harmonic, and retain all-energy omission for all sufficiently
rapid modulations at each fixed amplitude below one. -/
theorem exists_coupledBenchmarkWindingField_noFlatOn
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    {a : ℝ} (ha : 0 < a)
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 3/100 ∧ ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      ∀ᶠ N : ℕ in atTop, NoFlatOn (benchmarkWindingField G ε γ N) univ := by
  obtain ⟨ε₀,hε₀,hRef⟩ := benchmarkField_allEnergy_small G hGsym ha hG
  let ε := min ε₀ (3/100)/2
  have hε : 0 < ε := div_pos (lt_min hε₀ (by norm_num)) (by norm_num)
  have hε' : ε < 3/100 := by
    dsimp only [ε]
    linarith only [min_le_right ε₀ (3/100)]
  have hεbase : |ε| ≤ ε₀ := by
    rw [abs_of_pos hε]
    dsimp only [ε]
    linarith only [min_le_left ε₀ (3/100),hε₀]
  refine ⟨ε,hε,hε',fun γ hγ hγ' => ?_⟩
  exact eventually_benchmarkWindingField_noFlatOn G hGsym ha hG
    (by simpa only [abs_of_pos hε] using hε') hγ hγ' (hRef ε hεbase)

end PeriodicAcoustic.Class42
