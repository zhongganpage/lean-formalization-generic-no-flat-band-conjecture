import PeriodicAcoustic.Class40Benchmark

/-! The actual Fourier coefficients and spatial span of the Class 40
finite benchmark. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff

namespace PeriodicAcoustic.Class40

open Class43
attribute [local instance] circleHaarMeasureSpace
local instance benchmarkFourierCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def benchmarkPolynomial (ε : ℝ) : C(Cell,ℂ) :=
  (2 : ℂ) • mFourier 0 +
    (1/4 : ℂ) • (mFourier benchmarkLayerMode + mFourier (-benchmarkLayerMode)) +
    (49/50 : ℂ) • (mFourier benchmarkSecondMode + mFourier (-benchmarkSecondMode)) +
    (49/400 : ℂ) • (mFourier (benchmarkLayerMode+benchmarkSecondMode) +
      mFourier (benchmarkLayerMode+(-benchmarkSecondMode)) +
      mFourier ((-benchmarkLayerMode)+benchmarkSecondMode) +
      mFourier ((-benchmarkLayerMode)+(-benchmarkSecondMode))) +
    ((ε : ℂ)/2) • (mFourier benchmarkFirstMode + mFourier (-benchmarkFirstMode))

private theorem benchmarkPolynomial_apply (ε : ℝ) (x : Cell) :
    benchmarkPolynomial ε x = (benchmarkProfile ε x : ℂ) := by
  simp only [benchmarkPolynomial,benchmarkProfile,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,mFourier_zero,ContinuousMap.one_apply,
    Complex.re_eq_add_conj,mFourier_add,mFourier_neg]
  ring

private def benchmarkProbe (n : Index) : C(Cell,ℂ) →L[ℂ] ℂ :=
  (coefficientCLM n).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem benchmarkProbe_mode (n m : Index) :
    benchmarkProbe n (mFourier m) = if n = m then 1 else 0 := by
  classical
  change coefficientCLM n (mFourierLp 2 m) = _
  rw [coefficientCLM_apply,← coe_mFourierBasis,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n = m <;> simp [h]

private theorem benchmarkField_axial_probe (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) (n : Index) :
    fieldFourierCoeff (benchmarkField G ε) n 0 0 = benchmarkProbe n (benchmarkPolynomial ε) := by
  simp only [benchmarkProbe,ContinuousLinearMap.comp_apply,coefficientCLM_apply,mFourierCoeff_toLp,
    fieldFourierCoeff]
  congr 1
  funext x
  rw [benchmarkPolynomial_apply]
  simp [benchmarkField,stationaryField,horizontalLift]

/-- The first axial harmonic is genuinely present at every nonzero
perturbation amplitude. -/
theorem benchmarkField_firstMode_coefficient (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    fieldFourierCoeff (benchmarkField G ε) benchmarkFirstMode 0 0 = (ε : ℂ)/2 := by
  rw [benchmarkField_axial_probe]
  unfold benchmarkPolynomial
  simp only [map_add,map_smul,smul_eq_mul,benchmarkProbe_mode]
  simp (disch := decide) only [ite_eq_right, ite_eq_left, mul_zero, add_zero, zero_add, mul_one]

theorem benchmarkField_secondMode_coefficient (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    fieldFourierCoeff (benchmarkField G ε) benchmarkSecondMode 0 0 = (49/50 : ℂ) := by
  rw [benchmarkField_axial_probe]
  unfold benchmarkPolynomial
  simp only [map_add,map_smul,smul_eq_mul,benchmarkProbe_mode]
  simp (disch := decide) only [ite_eq_right, ite_eq_left, mul_zero, add_zero, zero_add, mul_one]

theorem benchmarkField_layerMode_coefficient (G : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ) :
    fieldFourierCoeff (benchmarkField G ε) benchmarkLayerMode 0 0 = (1/4 : ℂ) := by
  rw [benchmarkField_axial_probe]
  unfold benchmarkPolynomial
  simp only [map_add,map_smul,smul_eq_mul,benchmarkProbe_mode]
  simp (disch := decide) only [ite_eq_right, ite_eq_left, mul_zero, add_zero, zero_add, mul_one]

/-- The nonzero actual Fourier modes span the three-dimensional real
space at every nonzero perturbation amplitude. -/
theorem benchmarkField_full_spatial_fourier_span (G : Matrix (Fin 2) (Fin 2) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    Submodule.span ℝ {v : Phase | ∃ n : Index, v = (fun i => (n i : ℝ)) ∧
      ∃ i j, fieldFourierCoeff (benchmarkField G ε) n i j ≠ 0} = ⊤ := by
  let K : Set Phase := {v | ∃ n : Index, v = (fun i => (n i : ℝ)) ∧
    ∃ i j, fieldFourierCoeff (benchmarkField G ε) n i j ≠ 0}
  let v₁ : Phase := ![1,2,0]
  let v₂ : Phase := ![2,1,0]
  let v₃ : Phase := ![0,0,1]
  have hv₁ : v₁ ∈ K := by
    refine ⟨benchmarkFirstMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₁,benchmarkFirstMode]
    · rw [benchmarkField_firstMode_coefficient]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hε) (by norm_num)
  have hv₂ : v₂ ∈ K := by
    refine ⟨benchmarkSecondMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₂,benchmarkSecondMode]
    · rw [benchmarkField_secondMode_coefficient]
      norm_num
  have hv₃ : v₃ ∈ K := by
    refine ⟨benchmarkLayerMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₃,benchmarkLayerMode]
    · rw [benchmarkField_layerMode_coefficient]
      norm_num
  change Submodule.span ℝ K = ⊤
  apply top_unique
  intro v _
  have hv : v = ((2*v 1-v 0)/3) • v₁ + ((2*v 0-v 1)/3) • v₂ + v 2 • v₃ := by
    funext i
    fin_cases i <;> simp [v₁,v₂,v₃,Pi.add_apply,smul_eq_mul] <;> ring
  rw [hv]
  exact ((Submodule.span ℝ K).add_mem
    ((Submodule.span ℝ K).add_mem ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span hv₁))
      ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span hv₂)))
    ((Submodule.span ℝ K).smul_mem _ (Submodule.subset_span hv₃)))

end PeriodicAcoustic.Class40



