import PeriodicAcoustic.CottonDenominator
import PeriodicAcoustic.SmoothAngularGauge
import PeriodicAcoustic.PassiveRankOneThomas
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! The cleared Cotton components of an elliptic finite Fourier tensor
have finite Fourier support on the actual three-torus. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Cotton

open AngularBlocks
open private coordinateDerivation from PeriodicAcoustic.SmoothAngularGauge
open private rankOne_mFourier_smooth from PeriodicAcoustic.PassiveRankOneThomas
attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def smoothWave (n : Index) : SmoothPeriodic :=
  ⟨mFourier n, rankOne_mFourier_smooth n⟩

private def waveMonoid : Submonoid SmoothPeriodic where
  carrier := Set.range smoothWave
  one_mem' := ⟨0, Subtype.ext (by
    funext x
    change mFourier 0 x = 1
    rw [mFourier_zero]
    rfl)⟩
  mul_mem' := by
    rintro _ _ ⟨m,rfl⟩ ⟨n,rfl⟩
    refine ⟨m+n,Subtype.ext (funext fun x => ?_)⟩
    change mFourier (m+n) x = mFourier m x*mFourier n x
    exact mFourier_add

private def finiteWaveAlgebra : Subalgebra ℂ SmoothPeriodic :=
  Algebra.adjoin ℂ (waveMonoid : Set SmoothPeriodic)

private theorem smoothWave_mem (n : Index) : smoothWave n ∈ finiteWaveAlgebra :=
  Algebra.subset_adjoin ⟨n,rfl⟩

private theorem derivation_smoothWave (j : Coordinate) (n : Index) :
    coordinateDerivation j (smoothWave n) =
      (((2*Real.pi*(n j : ℝ) : ℝ) : ℂ)*Complex.I) • smoothWave n := by
  apply Subtype.ext
  funext x
  change coordinateDeriv j (mFourier n) x =
    (((2*Real.pi*(n j : ℝ) : ℝ) : ℂ)*Complex.I)*mFourier n x
  simpa only [coordinateDeriv, coordinateShift_zero, add_zero] using
    (wave_translation_deriv n j x 0).deriv

private theorem finiteWaveAlgebra_deriv (j : Coordinate) (f : SmoothPeriodic)
    (hf : f ∈ finiteWaveAlgebra) : coordinateDerivation j f ∈ finiteWaveAlgebra := by
  refine Algebra.adjoin_induction (p := fun y _ => coordinateDerivation j y ∈ finiteWaveAlgebra)
    (s := (waveMonoid : Set SmoothPeriodic)) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨n,rfl⟩
    rw [derivation_smoothWave]
    exact finiteWaveAlgebra.smul_mem (smoothWave_mem n) _
  · intro c
    rw [Derivation.map_algebraMap]
    exact finiteWaveAlgebra.zero_mem
  · intro u v _ _ hu hv
    rw [map_add]
    exact finiteWaveAlgebra.add_mem hu hv
  · intro u v hu hv hdu hdv
    rw [Derivation.leibniz]
    exact finiteWaveAlgebra.add_mem (finiteWaveAlgebra.mul_mem hu hdv)
      (finiteWaveAlgebra.mul_mem hv hdu)

private def evalSmooth (x : Cell) : SmoothPeriodic →ₐ[ℂ] ℂ where
  toFun f := f.val x
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem finiteWaveAlgebra_expansion (f : SmoothPeriodic) (hf : f ∈ finiteWaveAlgebra) :
    ∃ c : Index →₀ ℂ, ∀ x, f.val x = ∑ n ∈ c.support, c n*mFourier n x := by
  have hspan : f ∈ Submodule.span ℂ (Set.range smoothWave) := by
    change f ∈ (Algebra.adjoin ℂ (waveMonoid : Set SmoothPeriodic)).toSubmodule at hf
    rwa [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  refine ⟨c,fun x => ?_⟩
  have h := congrArg (evalSmooth x) hc
  rw [Finsupp.sum,map_sum] at h
  exact h.symm

/-- A real conductivity in the smooth complex algebra of the physical torus. -/
def smoothFieldMatrix (A : Field)
    (hA : ∀ i j, SmoothPeriodicScalar (fun x => (A x i j : ℂ))) :
    Matrix Coordinate Coordinate SmoothPeriodic :=
  fun i j => ⟨fun x => (A x i j : ℂ), hA i j⟩

def smoothTrigMatrix (A : TrigTensor) : Matrix Coordinate Coordinate SmoothPeriodic :=
  smoothFieldMatrix A.field fun i j => Complex.ofRealCLM.contDiff.comp (A.entry_smooth_lift i j)

abbrev smoothFieldCotton (A : Field)
    (hA : ∀ i j, SmoothPeriodicScalar (fun x => (A x i j : ℂ))) :
    Coordinate → Coordinate → Coordinate → SmoothPeriodic :=
  cottonComponent coordinateDerivation (smoothFieldMatrix A hA)

abbrev trigTensorCotton (A : TrigTensor) : Coordinate → Coordinate → Coordinate → SmoothPeriodic :=
  cottonComponent coordinateDerivation (smoothTrigMatrix A)

private theorem smoothTrigMatrix_mem (A : TrigTensor) (i j : Coordinate) :
    smoothTrigMatrix A i j ∈ finiteWaveAlgebra := by
  have h : smoothTrigMatrix A i j =
      algebraMap ℂ SmoothPeriodic (A.background i j) +
        ∑ n ∈ A.frequencies, (A.amplitude n i j • smoothWave n +
          (conj (A.amplitude n i j)) • smoothWave (-n)) := by
    apply Subtype.ext
    funext x
    change evalSmooth x (smoothTrigMatrix A i j) = evalSmooth x
      (algebraMap ℂ SmoothPeriodic (A.background i j) +
        ∑ n ∈ A.frequencies, (A.amplitude n i j • smoothWave n +
          (conj (A.amplitude n i j)) • smoothWave (-n)))
    simp only [map_add, map_sum, AlgHom.commutes, map_smul]
    change (A.field x i j : ℂ) = (A.background i j : ℂ) +
      ∑ n ∈ A.frequencies, (A.amplitude n i j*mFourier n x +
        (conj (A.amplitude n i j))*mFourier (-n) x)
    simpa only [mFourier_zero, ContinuousMap.one_apply, mul_one, add_zero] using A.field_mul_mode i j 0 x
  rw [h]
  exact finiteWaveAlgebra.add_mem (finiteWaveAlgebra.algebraMap_mem _) (finiteWaveAlgebra.sum_mem fun n _ =>
    finiteWaveAlgebra.add_mem (finiteWaveAlgebra.smul_mem (smoothWave_mem n) _)
      (finiteWaveAlgebra.smul_mem (smoothWave_mem (-n)) _))

private theorem smoothPeriodic_isUnit (f : SmoothPeriodic) (hf : ∀ x, f.val x ≠ 0) : IsUnit f := by
  have h : SmoothPeriodicScalar (fun x => (f.val x)⁻¹) := by
    have hf' : SmoothPeriodicScalar f.val := f.property
    exact hf'.inv (fun y => hf (torusProjection y))
  let g : SmoothPeriodic := ⟨fun x => (f.val x)⁻¹,h⟩
  have hfg : f*g = 1 := Subtype.ext (funext fun x => mul_inv_cancel₀ (hf x))
  exact ⟨⟨f,g,hfg,mul_comm f g ▸ hfg⟩,rfl⟩

theorem smoothTrigMatrix_det_eval (A : TrigTensor) (x : Cell) :
    (smoothTrigMatrix A).det.val x =
      ((Matrix.det (A.field x) : ℝ) : ℂ) := by
  have h := (evalSmooth x).map_det (smoothTrigMatrix A)
  change (smoothTrigMatrix A).det.val x = (Matrix.map (A.field x) Complex.ofRealHom).det at h
  exact h.trans (Complex.ofRealHom.map_det (A.field x)).symm

theorem symmetric_elliptic_det_ne_zero (A : Field) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A a) (hSym : ∀ x i j, A x i j = A x j i) (x : Cell) :
    Matrix.det (A x) ≠ 0 := by
  have hpos : Matrix.PosDef (A x) := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      change star (A x j i) = A x i j
      rw [star_trivial,hSym x j i]
    · intro v hv
      have hv' : ∃ i, v i ≠ 0 := by
        by_contra hn
        exact hv (funext fun i => not_ne_iff.mp (fun h => hn ⟨i,h⟩))
      obtain ⟨i,hi⟩ := hv'
      have hs : 0 < ∑ j, v j^2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
      have hp := (mul_pos ha hs).trans_le (hA x v)
      simp only [dotProduct,Matrix.mulVec,star_trivial,Finset.mul_sum]
      convert hp using 1
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
  exact ((Matrix.isUnit_iff_isUnit_det (A x)).mp hpos.isUnit).ne_zero

private theorem trigTensor_det_ne_zero (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) (x : Cell) :
    Matrix.det (A.field x) ≠ 0 :=
  symmetric_elliptic_det_ne_zero A.field ha hA A.field_symmetric x

/-- An explicit determinant power clears the Cotton tensor of the
actual inverse metric, with a finite coefficient array for every entry. -/
theorem trigTensor_cotton_finite_fourier (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) (i j k : Coordinate) :
    ∃ c : Index →₀ ℂ, ∀ x,
      (cottonComponent coordinateDerivation (smoothTrigMatrix A) i j k).val x *
        ((Matrix.det (A.field x) : ℝ) : ℂ)^7 =
      ∑ n ∈ c.support, c n*mFourier n x := by
  have hunit : IsUnit (smoothTrigMatrix A).det := smoothPeriodic_isUnit _ fun x => by
    rw [smoothTrigMatrix_det_eval]
    exact Complex.ofReal_ne_zero.mpr (trigTensor_det_ne_zero A ha hA x)
  obtain ⟨c,hc⟩ := finiteWaveAlgebra_expansion _
    (cotton_mul_det_pow_mem finiteWaveAlgebra coordinateDerivation (smoothTrigMatrix A)
      finiteWaveAlgebra_deriv (smoothTrigMatrix_mem A) hunit i j k)
  refine ⟨c,fun x => ?_⟩
  have he := hc x
  change _ * ((smoothTrigMatrix A).det.val x)^7 = _ at he
  rwa [smoothTrigMatrix_det_eval] at he

private theorem finite_wave_sum_zero (c : Index →₀ ℂ)
    (hc : ∀ x : Cell, ∑ n ∈ c.support, c n*mFourier n x = 0) : c = 0 := by
  let F : C(Cell, ℂ) := ∑ n ∈ c.support, c n • mFourier n
  have hF : F = 0 := by
    apply ContinuousMap.ext
    intro x
    simpa only [F, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.zero_apply] using hc x
  have hLp := congrArg (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure Cell) ℂ) hF
  simp only [F, map_sum, map_smul, map_zero] at hLp
  apply (orthonormal_mFourier (d := Coordinate)).linearIndependent.finsuppLinearCombination_injective
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.support_zero,
    Finset.sum_empty] using hLp

/-- Exact finite coefficient test for vanishing Cotton. Each finite
array is the Fourier numerator of the corresponding actual component. -/
theorem trigTensor_cotton_finite_test (A : TrigTensor) {a : ℝ}
    (ha : 0 < a) (hA : RealElliptic A.field a) :
    ∃ c : Coordinate → Coordinate → Coordinate → Index →₀ ℂ,
      (∀ i j k x, (cottonComponent coordinateDerivation (smoothTrigMatrix A) i j k).val x *
        ((Matrix.det (A.field x) : ℝ) : ℂ)^7 =
          ∑ n ∈ (c i j k).support, c i j k n*mFourier n x) ∧
      ((∀ i j k, c i j k = 0) ↔ ∀ i j k,
        cottonComponent coordinateDerivation (smoothTrigMatrix A) i j k = 0) := by
  classical
  choose c hc using fun i j k => trigTensor_cotton_finite_fourier A ha hA i j k
  refine ⟨c,hc,?_⟩
  constructor
  · intro h i j k
    apply Subtype.ext
    funext x
    have he := hc i j k x
    rw [h i j k, Finsupp.support_zero, Finset.sum_empty] at he
    exact (mul_eq_zero.mp he).resolve_right
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (trigTensor_det_ne_zero A ha hA x)))
  · intro h i j k
    apply finite_wave_sum_zero
    intro x
    have he := hc i j k x
    rw [h i j k] at he
    simpa using he.symm

end PeriodicAcoustic.Cotton
