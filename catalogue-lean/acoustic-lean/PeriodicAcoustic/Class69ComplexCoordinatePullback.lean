import PeriodicAcoustic.Class69ComplexDisplacementGauge
import PeriodicAcoustic.Class69WeightedCoordinateTransfer

/-! The complex gauge and an exact zero-phase coordinate map give the
covariant chain rule at every complex phase. -/

noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def complexCoordinateGradient (z : Fin 3 → ℂ) (j : Fin 3) (u : formGraph 0) : CellL2 :=
  formGraphGrad 0 j u+z j • formGraphValue 0 u

theorem complexCoordinateGradient_ae (z : Fin 3 → ℂ) (j : Fin 3) (u : formGraph 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      complexCoordinateGradient z j u x = formGraphGrad 0 j u x+z j*formGraphValue 0 u x := by
  filter_upwards [Lp.coeFn_add (formGraphGrad 0 j u) (z j • formGraphValue 0 u),
    Lp.coeFn_smul (z j) (formGraphValue 0 u)] with x hx hs
  change complexCoordinateGradient z j u x =
    formGraphGrad 0 j u x+(z j • formGraphValue 0 u : CellL2) x at hx
  exact hx.trans (congrArg (formGraphGrad 0 j u x + ·) hs)

structure ComplexFibreCoordinatePullback (F : Cell → Cell) (D : Field) (z : Fin 3 → ℂ) where
  map : formGraph 0 → formGraph 0
  bijective : Function.Bijective map
  map_zero : map 0 = 0
  gauge : Cell → ℂ
  value_ae : ∀ u, ∀ᵐ x ∂(volume : Measure Cell),
    formGraphValue 0 (map u) x = gauge x*formGraphValue 0 u (F x)
  grad_ae : ∀ u j, ∀ᵐ x ∂(volume : Measure Cell),
    complexCoordinateGradient z j (map u) x =
      gauge x*∑ i, (D x i j:ℂ)*complexCoordinateGradient z i u (F x)

private theorem sum_displacementMatrix_mul (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ)
    (z : Fin 3 → ℂ) (x : Cell) (j : Fin 3) :
    (∑ i, (displacementMatrix χ x i j:ℂ)*z i) =
      z j+∑ i, z i*coordinateDeriv j (fun y => (χ i y:ℂ)) x := by
  simp only [hχ.matrix_complex,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def complexFibreCoordinatePullback
    (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (z : Fin 3 → ℂ)
    (hF : Measure.QuasiMeasurePreserving (displacementMap χ) (volume : Measure Cell) volume)
    (P : FibreCoordinatePullback (displacementMap χ) (displacementMatrix χ) 0 0) :
    ComplexFibreCoordinatePullback (displacementMap χ) (displacementMatrix χ) z := by
  let hG := complexDisplacementGauge_smooth z χ hχ
  let hR := complexDisplacementGauge_smooth (fun i => -z i) χ hχ
  let G : C(Cell,ℂ) := ⟨complexDisplacementGauge z χ,hG.continuous⟩
  let R : C(Cell,ℂ) := ⟨complexDisplacementGauge (fun i => -z i) χ,hR.continuous⟩
  let M := smoothScalarGraphMul G hG
  let F := displacementMap χ
  have hM : Function.Bijective M := smoothScalarGraphMul_bijective G R hG hR
    (fun x => (mul_comm _ _).trans (complexDisplacementGauge_neg_mul z χ x))
  have hVal (u : formGraph 0) : ∀ᵐ x ∂(volume : Measure Cell),
      formGraphValue 0 (M (P.map u)) x = P.phase x*G x*formGraphValue 0 u (F x) := by
    filter_upwards [smoothScalarGraphMul_value_ae G hG (P.map u),P.value_ae u] with x h₁ h₂
    rw [h₁,h₂]
    ring
  have h0 : M (P.map 0) = 0 := by
    apply formGraph_zero_of_value_zero 0
    change formGraphValue 0 (smoothScalarGraphMul G hG (P.map 0)) = 0
    rw [map_zero,smoothScalarGraphMul_value,map_zero,map_zero]
  refine ⟨M ∘ P.map,hM.comp P.map.bijective,h0,fun x => P.phase x*G x,hVal,?_⟩
  intro u j
  filter_upwards [complexCoordinateGradient_ae z j (M (P.map u)),
    smoothScalarGraphMul_grad_ae G hG (P.map u) j,hVal u,P.grad_ae u j,P.value_ae u,
    ae_all_iff.mpr (fun i => hF.ae (complexCoordinateGradient_ae z i u))]
    with x hZ hG₀ hG₁ hP₀ hP₁ hY
  change complexCoordinateGradient z j (M (P.map u)) x = _
  rw [hZ,hG₀,hG₁,hP₀,hP₁]
  simp only [hY,mul_add,Finset.sum_add_distrib]
  have hK : (∑ i, (displacementMatrix χ x i j:ℂ)*(z i*formGraphValue 0 u (F x))) =
      (z j+∑ i, z i*coordinateDeriv j (fun y => (χ i y:ℂ)) x)*formGraphValue 0 u (F x) := by
    rw [← sum_displacementMatrix_mul χ hχ z x j,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact (mul_assoc _ _ _).symm
  rw [hK]
  change _ + scalarMomentum j (complexDisplacementGauge z χ) x * _ + _ = _
  rw [complexDisplacementGauge_momentum z χ hχ j x]
  change G x * _ + G x * _ * _ + _ = _
  ring

theorem complexFibreCoordinatePullback_cancel
    (χ : Fin 3 → Cell → ℝ) (hχ : SmoothDisplacement χ) (z : Fin 3 → ℂ)
    (hF : Measure.QuasiMeasurePreserving (displacementMap χ) (volume : Measure Cell) volume)
    (P : FibreCoordinatePullback (displacementMap χ) (displacementMatrix χ) 0 0) :
    ∀ᵐ x ∂(volume : Measure Cell),
      conj ((complexFibreCoordinatePullback χ hχ (fun i => conj (z i)) hF P).gauge x)*
        (complexFibreCoordinatePullback χ hχ z hF P).gauge x = 1 := by
  filter_upwards [P.phase_unit] with x hx
  change conj (P.phase x*complexDisplacementGauge (fun i => conj (z i)) χ x)*
    (P.phase x*complexDisplacementGauge z χ x) = 1
  rw [map_mul]
  calc
    _ = (conj (P.phase x)*P.phase x)*
        (conj (complexDisplacementGauge (fun i => conj (z i)) χ x)*complexDisplacementGauge z χ x) := by ring
    _ = _ := by rw [hx,complexDisplacementGauge_conj_mul,mul_one]

end PeriodicAcoustic.Class69

