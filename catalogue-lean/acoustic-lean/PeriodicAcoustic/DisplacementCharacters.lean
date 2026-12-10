import PeriodicAcoustic.ClassicalChartCharacters

/-! The character chain rule for the explicit lattice-equivariant map x ↦ x+χ(x). -/

noncomputable section

open UnitAddTorus MeasureTheory Filter
open scoped BigOperators Topology ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def displacementMap (χ : Fin 3 → Cell → ℝ) (x : Cell) : Cell :=
  x + torusProjection (fun i => χ i x)

def displacementPhase (a : Phase) (χ : Fin 3 → Cell → ℝ) (x : Cell) : ℂ :=
  Complex.exp (∑ i, (a i : ℂ) * (χ i x : ℂ) * Complex.I)

theorem displacementPhase_unit (a : Phase) (χ : Fin 3 → Cell → ℝ) (x : Cell) :
    conj (displacementPhase a χ x) * displacementPhase a χ x = 1 := by
  simp only [displacementPhase, ← Complex.exp_conj, ← Complex.exp_add, map_sum, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Finset.sum_neg_distrib, neg_add_cancel, Complex.exp_zero]

private def displacedWave (k : Phase) (χ : Fin 3 → Cell → ℝ) (n : Index) (x : Cell) : ℂ :=
  mFourier n x * displacementPhase (momentum k n) χ x

private theorem lifted_character (n : Index) (y : Phase) :
    mFourier n (torusProjection y) =
      Complex.exp (∑ i, ((2*Real.pi*n i : ℝ) : ℂ)*(y i : ℂ)*Complex.I) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProjection, fourier_coe_apply,
    Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

theorem displaced_character_identity (k : Phase) (χ : Fin 3 → Cell → ℝ) (n : Index) (x : Cell) :
    displacementPhase k χ x * mFourier n (displacementMap χ x) =
      mFourier n x * displacementPhase (momentum k n) χ x := by
  simp only [displacementMap, mFourier_eval_add, lifted_character, displacementPhase]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [momentum, Complex.ofReal_add]
  ring

private def phaseGrad (k : Phase) (χ : Fin 3 → Cell → ℝ) (n : Index) (p : Fin 3) (x : Cell) : ℂ :=
  ∑ i, (momentum k n i : ℂ) * coordinateDeriv p (fun y => (χ i y : ℂ)) x

private theorem displacedWave_cont (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ))) (n : Index) :
    Continuous (displacedWave k χ n) := by
  unfold displacedWave displacementPhase
  apply (mFourier n).continuous.mul
  exact Complex.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (hχ i).continuous).mul continuous_const)

private theorem phaseGrad_cont (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ))) (n : Index) (p : Fin 3) :
    Continuous (phaseGrad k χ n p) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul ((hχ i).coordinateDerivative p).continuous

private theorem displacedWave_hasDerivAt (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ))) (n : Index) (p : Fin 3) (x : Cell) (t : ℝ) :
    HasDerivAt (fun s : ℝ => displacedWave k χ n (x + coordinateShift p s))
      (Complex.I * (((2*Real.pi*n p : ℝ) : ℂ) + phaseGrad k χ n p (x + coordinateShift p t)) *
        displacedWave k χ n (x + coordinateShift p t)) t := by
  let y := x + coordinateShift p t
  let a := momentum k n
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((hχ i).hasDerivAt_translate x p t).const_mul (a i : ℂ)).mul_const Complex.I)
  have hh := (wave_translation_deriv n p x t).mul he.cexp
  apply hh.congr_deriv
  symm
  change Complex.I * (((2*Real.pi*n p : ℝ) : ℂ) + phaseGrad k χ n p y) *
    (mFourier n y * displacementPhase a χ y) =
    (((2*Real.pi*n p : ℝ) : ℂ) * Complex.I * mFourier n y) * displacementPhase a χ y +
    mFourier n y * (displacementPhase a χ y * (∑ i, (a i : ℂ) *
      coordinateDeriv p (fun z => (χ i z : ℂ)) y * Complex.I))
  rw [← Finset.sum_mul]
  change _ = _ + mFourier n y * (displacementPhase a χ y * (phaseGrad k χ n p y * Complex.I))
  ring

/-- The forward graph chain test is automatic for a smooth periodic
displacement when the L² pullback realizes the phase-corrected characters. -/
theorem chainOnCharacters_of_displacement (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ))) (D : Field) (hD : BoundedField D)
    (derivatives : ∀ x i p, (D x i p : ℂ) = (if i = p then 1 else 0) +
      coordinateDeriv p (fun y => (χ i y : ℂ)) x)
    (T : CellL2 →L[ℂ] CellL2)
    (hT : ∀ n, ∀ᵐ x ∂(volume : Measure Cell), T (mFourierBasis n) x =
      displacementPhase k χ x * mFourier n (displacementMap χ x)) :
    ChainOnCharacters k k T (chartJacobianFactor D hD T) := by
  let f (n : Index) : C(Cell,ℂ) := ⟨_, displacedWave_cont k χ hχ n⟩
  let d (n : Index) (p : Fin 3) : C(Cell,ℂ) :=
    ⟨fun x => Complex.I * (((2*Real.pi*n p : ℝ) : ℂ) + phaseGrad k χ n p x) * f n x,
      (continuous_const.mul (continuous_const.add (phaseGrad_cont k χ hχ n p))).mul (f n).continuous⟩
  apply chainOnCharacters_of_classical k k T _ f d
  · exact displacedWave_hasDerivAt k χ hχ
  · intro n
    filter_upwards [hT n] with x hx
    exact hx.trans (displaced_character_identity k χ n x)
  · intro n p
    filter_upwards [hT n, ae_all_iff.mpr (fun i => fieldEntryCLM_ae D hD i p (T (mFourierBasis n)))]
      with x hv hg
    have hmode : T (mFourierBasis n) x = f n x := hv.trans (displaced_character_identity k χ n x)
    change -Complex.I * (Complex.I * (((2*Real.pi*n p : ℝ) : ℂ) + phaseGrad k χ n p x) * f n x) +
      (k p : ℂ)*f n x = ∑ i, (momentum k n i : ℂ) * (fieldEntryCLM D hD i p (T (mFourierBasis n)) x)
    simp only [hg, hmode, derivatives, add_mul, mul_add, Finset.sum_add_distrib]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (∑ i, (momentum k n i : ℂ) * (coordinateDeriv p (fun y => (χ i y : ℂ)) x * f n x)) =
        phaseGrad k χ n p x * f n x by simp only [phaseGrad, Finset.sum_mul, mul_assoc]]
    simp only [momentum, Complex.ofReal_add]
    linear_combination -(((2*Real.pi*n p : ℝ) : ℂ) + phaseGrad k χ n p x) * f n x * Complex.I_sq

private theorem pullback_character_ae (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (T : CellL2 →L[ℂ] CellL2) (hF : Measure.QuasiMeasurePreserving (displacementMap χ)
      (volume : Measure Cell) volume)
    (hT : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x =
      displacementPhase k χ x * g (displacementMap χ x)) (n : Index) :
    ∀ᵐ x ∂(volume : Measure Cell), T (mFourierBasis n) x =
      displacementPhase k χ x * mFourier n (displacementMap χ x) := by
  have he : (fun x => mFourierBasis (d := Fin 3) n x) =ᵐ[volume] mFourier n := by
    rw [coe_mFourierBasis]
    exact coeFn_mFourierLp 2 n
  filter_upwards [hT (mFourierBasis n), hF.ae_eq_comp he] with x hx h
  exact hx.trans (congrArg (fun z => displacementPhase k χ x * z) h)

/-- The forward and inverse lifted chain rules yield a graph equivalence
from the L² pullback, given the two null-set preserving smooth displacements. -/
theorem exists_fibreCoordinatePullback_of_displacements (k : Phase) (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ)))
    (hψ : ∀ i, SmoothPeriodicScalar (fun x => (ψ i x : ℂ)))
    (D R : Field) (hD : BoundedField D) (hR : BoundedField R)
    (dχ : ∀ x i p, (D x i p : ℂ) = (if i = p then 1 else 0) +
      coordinateDeriv p (fun y => (χ i y : ℂ)) x)
    (dψ : ∀ x i p, (R x i p : ℂ) = (if i = p then 1 else 0) +
      coordinateDeriv p (fun y => (ψ i y : ℂ)) x)
    (T : CellL2 ≃L[ℂ] CellL2)
    (hF : Measure.QuasiMeasurePreserving (displacementMap χ) (volume : Measure Cell) volume)
    (hG : Measure.QuasiMeasurePreserving (displacementMap ψ) (volume : Measure Cell) volume)
    (hT : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T g x =
      displacementPhase k χ x * g (displacementMap χ x))
    (hI : ∀ g : CellL2, ∀ᵐ x ∂(volume : Measure Cell), T.symm g x =
      displacementPhase k ψ x * g (displacementMap ψ x)) :
    Nonempty (FibreCoordinatePullback (displacementMap χ) D k k) :=
  exists_fibreCoordinatePullback_of_characters k k _ D hD T (displacementPhase k χ)
    (Eventually.of_forall (displacementPhase_unit k χ)) hT
    (chainOnCharacters_of_displacement k χ hχ D hD dχ T.toContinuousLinearMap
      (pullback_character_ae k χ _ hF hT)) _
    (chainOnCharacters_of_displacement k ψ hψ R hR dψ T.symm.toContinuousLinearMap
      (pullback_character_ae k ψ _ hG hI))

end PeriodicAcoustic
