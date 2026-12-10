import PeriodicAcoustic.Class69WeakCircleMomentum
import PeriodicAcoustic.Class69CircleProfileMultiplier
import PeriodicAcoustic.Class18FrozenBlochGauge

/-! The frozen axial channel is a closed Hilbert Fourier graph with
the exact two-sided complex pencil and flux residual. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace PeriodicAcoustic.Class18

open Class69

attribute [local instance] circleHaarMeasureSpace

abbrev FrozenCircleAmbient := PiLp 2 (fun _ : Fin 2 => AxialCircleL2)

def frozenCircleMomentumLabel (n : ℤ) : ℝ := 2*Real.pi*(n:ℝ)

private def frozenCircleCoeffCLM (n : ℤ) : AxialCircleL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).comp
    fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

private theorem frozenCircleCoeffCLM_apply (n : ℤ) (u : AxialCircleL2) :
    frozenCircleCoeffCLM n u = fourierCoeff u n := fourierBasis_repr u n

private def frozenCircleDerivativeConstraint (n : ℤ) : FrozenCircleAmbient →L[ℂ] ℂ :=
  (frozenCircleCoeffCLM n).comp (PiLp.proj 2 _ 1)-
    (frozenCircleMomentumLabel n:ℂ) • (frozenCircleCoeffCLM n).comp (PiLp.proj 2 _ 0)

def frozenCircleGraph : Submodule ℂ FrozenCircleAmbient :=
  ⨅ n : ℤ, (frozenCircleDerivativeConstraint n).ker

theorem mem_frozenCircleGraph (u : FrozenCircleAmbient) :
    u ∈ frozenCircleGraph ↔ AxialWeakMomentum (u 0) (u 1) := by
  simp [frozenCircleGraph,frozenCircleDerivativeConstraint,LinearMap.mem_ker,sub_eq_zero,
    AxialWeakMomentum,frozenCircleMomentumLabel,frozenCircleCoeffCLM_apply]

theorem isClosed_frozenCircleGraph : IsClosed (frozenCircleGraph : Set FrozenCircleAmbient) := by
  simp only [frozenCircleGraph,Submodule.coe_iInf]
  exact isClosed_iInter fun n => (frozenCircleDerivativeConstraint n).isClosed_ker

instance : CompleteSpace frozenCircleGraph := isClosed_frozenCircleGraph.completeSpace_coe

def frozenCircleValue : frozenCircleGraph →L[ℂ] AxialCircleL2 :=
  (PiLp.proj 2 _ 0).comp frozenCircleGraph.subtypeL

def frozenCircleMomentum : frozenCircleGraph →L[ℂ] AxialCircleL2 :=
  (PiLp.proj 2 _ 1).comp frozenCircleGraph.subtypeL

theorem frozenCircleMomentum_weak (u : frozenCircleGraph) :
    AxialWeakMomentum (frozenCircleValue u) (frozenCircleMomentum u) :=
  (mem_frozenCircleGraph u.val).mp u.property

theorem frozenCircleGraph_inner (u v : frozenCircleGraph) :
    inner ℂ v u = inner ℂ (frozenCircleValue v) (frozenCircleValue u)+
      inner ℂ (frozenCircleMomentum v) (frozenCircleMomentum u) := by
  change inner ℂ v.val u.val = inner ℂ (v.val 0) (u.val 0)+inner ℂ (v.val 1) (u.val 1)
  rw [PiLp.inner_apply,Fin.sum_univ_two]

private theorem frozenCircle_fourierBasis_coeff (n m : ℤ) :
    fourierCoeff (fourierBasis n : AxialCircleL2) m = if m=n then 1 else 0 := by
  rw [← fourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]

def frozenCircleBasisVector (n : ℤ) : frozenCircleGraph :=
  ⟨WithLp.toLp 2 (fun i : Fin 2 => if i=0 then fourierBasis n else
    (frozenCircleMomentumLabel n:ℂ) • fourierBasis n),by
    apply (mem_frozenCircleGraph _).mpr
    intro m
    change fourierCoeff ((frozenCircleMomentumLabel n:ℂ) • (fourierBasis n : AxialCircleL2)) m =
      (frozenCircleMomentumLabel m:ℂ)*fourierCoeff (fourierBasis n : AxialCircleL2) m
    rw [← frozenCircleCoeffCLM_apply,map_smul,frozenCircleCoeffCLM_apply,smul_eq_mul,
      frozenCircle_fourierBasis_coeff]
    by_cases h : m=n
    · simp [h]
    · simp [h]⟩

def frozenCircleKinetic (k : ℂ) : frozenCircleGraph →L[ℂ] AxialCircleL2 :=
  frozenCircleMomentum+k • frozenCircleValue

def frozenCirclePencil (a W : C(UnitAddCircle,ℝ)) (k : ℂ) : frozenCircleGraph →L[ℂ] frozenCircleGraph :=
  (frozenCircleKinetic (conj k)).adjoint.comp ((axialCircleProfileMultiplier a).comp (frozenCircleKinetic k))+
    frozenCircleValue.adjoint.comp ((axialCircleProfileMultiplier W).comp frozenCircleValue)

theorem frozenCirclePencil_pairing (a W : C(UnitAddCircle,ℝ)) (k : ℂ) (v u : frozenCircleGraph) :
    inner ℂ v (frozenCirclePencil a W k u) =
      inner ℂ (frozenCircleKinetic (conj k) v)
        (axialCircleProfileMultiplier a (frozenCircleKinetic k u))+
      inner ℂ (frozenCircleValue v) (axialCircleProfileMultiplier W (frozenCircleValue u)) := by
  simp only [frozenCirclePencil,add_apply,inner_add_right,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem frozenCirclePencil_flux_residual_momentum
    (a W : C(UnitAddCircle,ℝ)) (k : ℂ) (u : frozenCircleGraph) :
    let f := frozenCircleValue u
    let w := frozenCirclePencil a W k u
    let q := axialCircleProfileMultiplier a (frozenCircleKinetic k u)
    AxialWeakMomentum (q-frozenCircleMomentum w)
      (frozenCircleValue w-k • q-axialCircleProfileMultiplier W f) := by
  intro f w q n
  let v := frozenCircleBasisVector n
  have hv : frozenCircleValue v = fourierBasis n := rfl
  have hd : frozenCircleMomentum v = (frozenCircleMomentumLabel n:ℂ) • fourierBasis n := rfl
  have hLeft := frozenCircleGraph_inner w v
  have hRight := frozenCirclePencil_pairing a W k v u
  change inner ℂ v w = inner ℂ (frozenCircleKinetic (conj k) v) q+
    inner ℂ (frozenCircleValue v) (axialCircleProfileMultiplier W f) at hRight
  simp only [frozenCircleKinetic,add_apply,smul_apply,hv,hd,← add_smul,
    inner_smul_left,inner_smul_left,inner_smul_left,map_add,Complex.conj_ofReal,Complex.conj_conj]
    at hLeft hRight
  have hCoeff (z : AxialCircleL2) : inner ℂ (fourierBasis n) z = fourierCoeff z n := by
    rw [← fourierBasis_repr,HilbertBasis.repr_apply_apply]
  simp only [hCoeff] at hLeft hRight
  have hSub (x y : AxialCircleL2) : fourierCoeff (x-y) n = fourierCoeff x n-fourierCoeff y n := by
    rw [← frozenCircleCoeffCLM_apply,map_sub,frozenCircleCoeffCLM_apply,frozenCircleCoeffCLM_apply]
  have hSm (x : AxialCircleL2) (z : ℂ) : fourierCoeff (z • x) n = z*fourierCoeff x n := by
    rw [← frozenCircleCoeffCLM_apply,map_smul,frozenCircleCoeffCLM_apply,smul_eq_mul]
  change fourierCoeff (frozenCircleValue w-k • q-axialCircleProfileMultiplier W f) n =
    ((2*Real.pi*(n:ℝ):ℝ):ℂ)*fourierCoeff (q-frozenCircleMomentum w) n
  rw [hSub,hSub,hSm,hSub]
  unfold frozenCircleMomentumLabel at hLeft hRight
  linear_combination hRight-hLeft

end PeriodicAcoustic.Class18
