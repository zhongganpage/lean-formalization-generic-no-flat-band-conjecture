import PeriodicAcoustic.Class69SmoothScalarGraphMul
import PeriodicAcoustic.DisplacementDifferential

/-! The genuinely complex periodic Bloch gauge preserves the graph,
with its exact momentum derivative and inverse. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

def complexDisplacementGauge (z : Fin 3 → ℂ) (χ : Fin 3 → Cell → ℝ) (x : Cell) : ℂ :=
  Complex.exp (∑ i, z i * (χ i x : ℂ) * Complex.I)

theorem complexDisplacementGauge_smooth (z : Fin 3 → ℂ) (χ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) : SmoothPeriodicScalar (complexDisplacementGauge z χ) := by
  unfold SmoothPeriodicScalar complexDisplacementGauge
  exact Complex.contDiff_exp.comp (ContDiff.sum (fun i _ =>
    (contDiff_const.mul (hχ.complex_coord i)).mul contDiff_const))

theorem complexDisplacementGauge_conj_mul (z : Fin 3 → ℂ) (χ : Fin 3 → Cell → ℝ) (x : Cell) :
    conj (complexDisplacementGauge (fun i => conj (z i)) χ x)*complexDisplacementGauge z χ x = 1 := by
  simp only [complexDisplacementGauge,← Complex.exp_conj,← Complex.exp_add,map_sum,map_mul,
    Complex.conj_conj,Complex.conj_ofReal,Complex.conj_I,mul_neg,Finset.sum_neg_distrib,
    neg_add_cancel,Complex.exp_zero]

theorem complexDisplacementGauge_neg_mul (z : Fin 3 → ℂ) (χ : Fin 3 → Cell → ℝ) (x : Cell) :
    complexDisplacementGauge (fun i => -z i) χ x*complexDisplacementGauge z χ x = 1 := by
  simp only [complexDisplacementGauge,← Complex.exp_add,neg_mul,Finset.sum_neg_distrib,
    neg_add_cancel,Complex.exp_zero]

theorem complexDisplacementGauge_momentum (z : Fin 3 → ℂ) (χ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (j : Fin 3) (x : Cell) :
    scalarMomentum j (complexDisplacementGauge z χ) x =
      complexDisplacementGauge z χ x*∑ i, z i*coordinateDeriv j (fun y => (χ i y:ℂ)) x := by
  have hE := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((hχ.complex_coord i).hasDerivAt_translate x j 0).const_mul (z i)).mul_const Complex.I)
  have hD := hE.cexp.deriv
  change -Complex.I * deriv (fun s => complexDisplacementGauge z χ (x+coordinateShift j s)) 0 = _
  unfold complexDisplacementGauge
  rw [hD]
  have hZ : coordinateShift j (0:ℝ) = 0 := by
    simp [coordinateShift]
  simp only [hZ,add_zero]
  change -Complex.I * (complexDisplacementGauge z χ x *
    ∑ i, z i*coordinateDeriv j (fun y => (χ i y:ℂ)) x*Complex.I) =
    complexDisplacementGauge z χ x*∑ i, z i*coordinateDeriv j (fun y => (χ i y:ℂ)) x
  rw [← Finset.sum_mul]
  linear_combination -(complexDisplacementGauge z χ x *
    (∑ i, z i * coordinateDeriv j (fun y => (χ i y:ℂ)) x))*Complex.I_sq

/-- The graph gauge is the unique smooth multiplier with this value.
Its weak momentum is given by the closed graph product rule. -/
def smoothScalarGraphMul (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (u : formGraph 0) : formGraph 0 :=
  (exists_smoothScalarGraphMultiplier f hf 0 u).choose

theorem smoothScalarGraphMul_value (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (u : formGraph 0) :
    formGraphValue 0 (smoothScalarGraphMul f hf u) = continuousScalarL2Mul f (formGraphValue 0 u) :=
  (exists_smoothScalarGraphMultiplier f hf 0 u).choose_spec.1

theorem smoothScalarGraphMul_grad (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (u : formGraph 0) (j : Fin 3) :
    formGraphGrad 0 j (smoothScalarGraphMul f hf u) =
      continuousScalarL2Mul f (formGraphGrad 0 j u)+
        continuousScalarL2Mul ⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩
          (formGraphValue 0 u) :=
  (exists_smoothScalarGraphMultiplier f hf 0 u).choose_spec.2 j

theorem smoothScalarGraphMul_value_ae (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue 0 (smoothScalarGraphMul f hf u) x = f x*formGraphValue 0 u x := by
  rw [smoothScalarGraphMul_value]
  exact continuousScalarL2Mul_ae f (formGraphValue 0 u)

theorem smoothScalarGraphMul_grad_ae (f : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (u : formGraph 0) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure Cell),
    formGraphGrad 0 j (smoothScalarGraphMul f hf u) x =
      f x*formGraphGrad 0 j u x+scalarMomentum j f x*formGraphValue 0 u x := by
  let d : C(Cell,ℂ) := ⟨scalarMomentum j f,(smooth_scalarMomentum hf j).continuous⟩
  let a := continuousScalarL2Mul f (formGraphGrad 0 j u)
  let b := continuousScalarL2Mul d (formGraphValue 0 u)
  rw [smoothScalarGraphMul_grad]
  change ∀ᵐ x ∂(volume : Measure Cell), (a+b : CellL2) x = _
  filter_upwards [Lp.coeFn_add a b,continuousScalarL2Mul_ae f (formGraphGrad 0 j u),
    continuousScalarL2Mul_ae d (formGraphValue 0 u)] with x hx ha hb
  change a x = _ at ha
  change b x = _ at hb
  exact hx.trans (congrArg₂ (·+·) ha hb)

private theorem smoothScalarGraphMul_leftInverse (f g : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (hg : SmoothPeriodicScalar g) (h : ∀ x, f x*g x = 1) :
    Function.LeftInverse (smoothScalarGraphMul f hf) (smoothScalarGraphMul g hg) := by
  intro u
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply Lp.ext
  filter_upwards [smoothScalarGraphMul_value_ae f hf (smoothScalarGraphMul g hg u),
    smoothScalarGraphMul_value_ae g hg u] with x hx hy
  rw [hx,hy,← mul_assoc,h x,one_mul]

theorem smoothScalarGraphMul_bijective (f g : C(Cell,ℂ)) (hf : SmoothPeriodicScalar f)
    (hg : SmoothPeriodicScalar g) (h : ∀ x, f x*g x = 1) :
    Function.Bijective (smoothScalarGraphMul f hf) := by
  have h' (x : Cell) : g x*f x = 1 := (mul_comm _ _).trans (h x)
  exact ⟨(smoothScalarGraphMul_leftInverse g f hg hf h').injective,
    (smoothScalarGraphMul_leftInverse f g hf hg h).surjective⟩

end PeriodicAcoustic.Class69

