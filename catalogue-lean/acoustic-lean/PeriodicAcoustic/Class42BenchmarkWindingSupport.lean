import PeriodicAcoustic.Class42BenchmarkWinding

/-! The rapid modulation leaves the slow Fourier coefficients of the
literal benchmark in place. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class42

open Class40 Class43

attribute [local instance] circleHaarMeasureSpace
local instance BenchmarkWindingSupportCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The full tensor has a coercivity floor independent of the winding
degree. It is the minimum of the fixed transverse floor and the
uniform axial floor. -/
theorem benchmarkWindingField_realElliptic
    (G : Matrix (Fin 2) (Fin 2) ℝ) {a ε γ : ℝ}
    (hG : ∀ v : TransversePhase, a*(v 0^2+v 1^2) ≤ transverseQuadratic G v)
    (hε : |ε| < 3/100) (hγ : 0 ≤ γ) (hγ' : γ < 1) (N : ℕ) :
    RealElliptic (benchmarkWindingField G ε γ N) (min a ((3/100-|ε|)*(1-γ))) := by
  intro x v
  let u : TransversePhase := fun j => v j.succ
  let c := (3/100-|ε|)*(1-γ)
  have hQ :
      (∑ i, ∑ j, benchmarkWindingField G ε γ N x i j*(v i*v j)) =
        benchmarkWindingProfile ε γ N x*v 0^2+transverseQuadratic G u := by
    have h₁ (x : ℝ) (f : Fin 2 → ℝ) : Fin.cases x f 1 = f 0 := rfl
    have h₂ (x : ℝ) (f : Fin 2 → ℝ) : Fin.cases x f 2 = f 1 := rfl
    simp [benchmarkWindingField,stationaryField,horizontalLift,Fin.sum_univ_three,
      Fin.sum_univ_two,transverseQuadratic,u,h₁,h₂]
    ring
  rw [hQ,Fin.sum_univ_three]
  have hAx : min a c ≤ benchmarkWindingProfile ε γ N x :=
    (min_le_right _ _).trans (benchmarkWindingProfile_floor hε hγ hγ' N x)
  have hT : min a c*(u 0^2+u 1^2) ≤ transverseQuadratic G u :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hG u)
  change min a c*(v 0^2+v 1^2+v 2^2) ≤
    benchmarkWindingProfile ε γ N x*v 0^2+transverseQuadratic G u
  change min a c*(v 1^2+v 2^2) ≤ transverseQuadratic G u at hT
  nlinarith only [mul_le_mul_of_nonneg_right hAx (sq_nonneg (v 0)),hT]

private def referencePolynomial (ε : ℝ) : C(Cell,ℂ) :=
  (2 : ℂ) • mFourier 0 +
    (1/4 : ℂ) • (mFourier benchmarkLayerMode + mFourier (-benchmarkLayerMode)) +
    (49/50 : ℂ) • (mFourier benchmarkSecondMode + mFourier (-benchmarkSecondMode)) +
    (49/400 : ℂ) • (mFourier (benchmarkLayerMode+benchmarkSecondMode) +
      mFourier (benchmarkLayerMode+(-benchmarkSecondMode)) +
      mFourier ((-benchmarkLayerMode)+benchmarkSecondMode) +
      mFourier ((-benchmarkLayerMode)+(-benchmarkSecondMode))) +
    ((ε : ℂ)/2) • (mFourier benchmarkFirstMode + mFourier (-benchmarkFirstMode))

private theorem referencePolynomial_apply (ε : ℝ) (x : Cell) :
    referencePolynomial ε x = (benchmarkProfile ε x : ℂ) := by
  simp only [referencePolynomial,benchmarkProfile,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat,mFourier_zero,ContinuousMap.one_apply,
    Complex.re_eq_add_conj,mFourier_add,mFourier_neg]
  ring

private def coefficientProbe (n : Index) : C(Cell,ℂ) →L[ℂ] ℂ :=
  (coefficientCLM n).comp (ContinuousMap.toLp 2 volume ℂ)

private theorem coefficientProbe_apply (n : Index) (f : C(Cell,ℂ)) :
    coefficientProbe n f = mFourierCoeff f n := by
  simp only [coefficientProbe,ContinuousLinearMap.comp_apply,coefficientCLM_apply,mFourierCoeff_toLp]

private theorem coefficientProbe_mode (n m : Index) :
    coefficientProbe n (mFourier m) = if n = m then 1 else 0 := by
  classical
  change coefficientCLM n (mFourierLp 2 m) = _
  rw [coefficientCLM_apply,← coe_mFourierBasis,← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply]
  by_cases h : n = m <;> simp [h]

private theorem coefficientProbe_mul_mode (n r : Index) (f : C(Cell,ℂ)) :
    coefficientProbe n (f*mFourier r) = coefficientProbe (n-r) f := by
  rw [coefficientProbe_apply,coefficientProbe_apply,mFourierCoeff,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [ContinuousMap.mul_apply,smul_eq_mul,show -(n-r) = -n+r by abel,mFourier_add]
  ring

private theorem referencePolynomial_probe_eq_zero (ε : ℝ) (n : Index)
    (hn : n 1 < -2 ∨ 2 < n 1) : coefficientProbe n (referencePolynomial ε) = 0 := by
  have hneq (r : Index) (hr : -2 ≤ r 1 ∧ r 1 ≤ 2) : n ≠ r := by
    intro h
    have he := congrFun h 1
    omega
  simp only [referencePolynomial,map_add,map_smul,smul_eq_mul,coefficientProbe_mode]
  simp (disch := (apply hneq; norm_num [benchmarkFirstMode,benchmarkSecondMode,
    benchmarkLayerMode,Pi.add_apply,Pi.neg_apply]))
    only [ite_eq_right,mul_zero,add_zero]

private def windingPolynomial (ε γ : ℝ) (N : ℕ) : C(Cell,ℂ) :=
  let f := referencePolynomial ε
  let r := benchmarkWindingMode N
  f + ((γ : ℂ)/2) • (f*mFourier r+f*mFourier (-r))

private theorem windingPolynomial_apply (ε γ : ℝ) (N : ℕ) (x : Cell) :
    windingPolynomial ε γ N x = (benchmarkWindingProfile ε γ N x : ℂ) := by
  simp only [windingPolynomial,benchmarkWindingProfile,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul,referencePolynomial_apply,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.re_eq_add_conj,mFourier_neg]
  ring

private theorem windingPolynomial_probe_eq_reference (ε γ : ℝ) {N : ℕ} (hN : 5 ≤ N)
    (q : Index) (hq : |q 1| ≤ 2) :
    coefficientProbe q (windingPolynomial ε γ N) = coefficientProbe q (referencePolynomial ε) := by
  have hq' := abs_le.mp hq
  let r := benchmarkWindingMode N
  have hr : r 1 = (N : ℤ) := rfl
  have hminus : (q-r) 1 < -2 := by
    rw [Pi.sub_apply,hr]
    omega
  have hplus : 2 < (q-(-r)) 1 := by
    rw [Pi.sub_apply,Pi.neg_apply,hr]
    omega
  simp only [windingPolynomial,map_add,map_smul,smul_eq_mul,coefficientProbe_mul_mode]
  rw [referencePolynomial_probe_eq_zero ε (q-r) (Or.inl hminus),
    referencePolynomial_probe_eq_zero ε (q-(-r)) (Or.inr hplus)]
  ring

/-- For winding degree at least five, every axial coefficient with
first transverse label at most two in absolute value is unchanged. -/
theorem benchmarkWindingField_slowCoefficient
    (G : Matrix (Fin 2) (Fin 2) ℝ) (ε γ : ℝ) {N : ℕ} (hN : 5 ≤ N)
    (q : Index) (hq : |q 1| ≤ 2) :
    fieldFourierCoeff (benchmarkWindingField G ε γ N) q 0 0 =
      fieldFourierCoeff (benchmarkField G ε) q 0 0 := by
  unfold fieldFourierCoeff
  have hW : (fun x => (benchmarkWindingField G ε γ N x 0 0 : ℂ)) =
      (windingPolynomial ε γ N : Cell → ℂ) := by
    funext x
    rw [windingPolynomial_apply]
    simp [benchmarkWindingField,stationaryField,horizontalLift]
  have hB : (fun x => (benchmarkField G ε x 0 0 : ℂ)) = (referencePolynomial ε : Cell → ℂ) := by
    funext x
    rw [referencePolynomial_apply]
    simp [benchmarkField,stationaryField,horizontalLift]
  rw [hW,hB,← coefficientProbe_apply,← coefficientProbe_apply]
  exact windingPolynomial_probe_eq_reference ε γ hN q hq

/-- The preserved coupled harmonics and transverse layer still span
all three spatial frequency directions. -/
theorem benchmarkWindingField_full_spatial_fourier_span
    (G : Matrix (Fin 2) (Fin 2) ℝ) {ε : ℝ} (hε : ε ≠ 0) (γ : ℝ) {N : ℕ} (hN : 5 ≤ N) :
    Submodule.span ℝ {v : Phase | ∃ q : Index, v = (fun i => (q i : ℝ)) ∧
      ∃ i j, fieldFourierCoeff (benchmarkWindingField G ε γ N) q i j ≠ 0} = ⊤ := by
  let S : Set Phase := {v | ∃ q : Index, v = (fun i => (q i : ℝ)) ∧
    ∃ i j, fieldFourierCoeff (benchmarkWindingField G ε γ N) q i j ≠ 0}
  let v₁ : Phase := ![1,2,0]
  let v₂ : Phase := ![2,1,0]
  let v₃ : Phase := ![0,0,1]
  have hv₁ : v₁ ∈ S := by
    refine ⟨benchmarkFirstMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₁,benchmarkFirstMode]
    · rw [benchmarkWindingField_slowCoefficient G ε γ hN _ (by norm_num [benchmarkFirstMode]),
        benchmarkField_firstMode_coefficient]
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr hε) (by norm_num)
  have hv₂ : v₂ ∈ S := by
    refine ⟨benchmarkSecondMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₂,benchmarkSecondMode]
    · rw [benchmarkWindingField_slowCoefficient G ε γ hN _ (by norm_num [benchmarkSecondMode]),
        benchmarkField_secondMode_coefficient]
      norm_num
  have hv₃ : v₃ ∈ S := by
    refine ⟨benchmarkLayerMode,?_,0,0,?_⟩
    · funext i
      fin_cases i <;> norm_num [v₃,benchmarkLayerMode]
    · rw [benchmarkWindingField_slowCoefficient G ε γ hN _ (by norm_num [benchmarkLayerMode]),
        benchmarkField_layerMode_coefficient]
      norm_num
  change Submodule.span ℝ S = ⊤
  apply top_unique
  intro v _
  have hv : v = ((2*v 1-v 0)/3) • v₁ + ((2*v 0-v 1)/3) • v₂ + v 2 • v₃ := by
    funext i
    fin_cases i <;> simp [v₁,v₂,v₃,Pi.add_apply,smul_eq_mul] <;> ring
  rw [hv]
  exact ((Submodule.span ℝ S).add_mem
    ((Submodule.span ℝ S).add_mem ((Submodule.span ℝ S).smul_mem _ (Submodule.subset_span hv₁))
      ((Submodule.span ℝ S).smul_mem _ (Submodule.subset_span hv₂)))
    ((Submodule.span ℝ S).smul_mem _ (Submodule.subset_span hv₃)))

end PeriodicAcoustic.Class42
