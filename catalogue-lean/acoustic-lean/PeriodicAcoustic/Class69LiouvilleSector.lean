import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic

/-! Algebraic preservation of the actual energy-dependent Liouville
eigenspace under the second transverse operator. -/

namespace PeriodicAcoustic.Class69

/-- The two separated operators shifted by the fixed transverse
eigenvalue preserve their common sum kernel. -/
theorem commute_summand_maps_sum_kernel
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (P Q : Module.End ℂ X) (hComm : Commute P Q)
    {u : X} (hZero : (P+Q) u = 0) :
    (P+Q) (P u) = 0 := by
  have hQ : Q (P u) = P (Q u) := (DFunLike.congr_fun hComm.eq u).symm
  change P (P u)+Q (P u) = 0
  rw [hQ,← map_add]
  change P ((P+Q) u) = 0
  rw [hZero,map_zero]

/-- The exact Liouville relations reduce the invariant subspace
calculation to commutation between the two coordinate operators.
The only mass assumption needed at this step is injectivity. -/
theorem liouvilleSecond_preserves_first_eigenspace
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (T₁ T₂ Q₁ Q₂ U V M : Module.End ℂ X) (d ν : ℂ)
    (hM : M = U+V) (hInject : Function.Injective M)
    (hT₁ : M*T₁ = Q₁+Q₂)
    (hT₂ : T₂ = d • T₁ - U*T₁+Q₁)
    (hComm : Commute (Q₁-ν • U) (Q₂-ν • V)) {u : X}
    (hu : T₁ u = ν • u) :
    T₁ (T₂ u) = ν • T₂ u := by
  let P := Q₁-ν • U
  let Q := Q₂-ν • V
  have hCalc (x : X) : (P+Q) x = M (T₁ x-ν • x) := by
    have hFirst : M (T₁ x) = Q₁ x+Q₂ x := DFunLike.congr_fun hT₁ x
    have hMass : M x = U x+V x := DFunLike.congr_fun hM x
    rw [map_sub,map_smul,hFirst,hMass,smul_add]
    change (Q₁ x-ν • U x)+(Q₂ x-ν • V x) = _
    abel
  have hZero : (P+Q) u = 0 := by rw [hCalc,hu,sub_self,map_zero]
  have hPu := commute_summand_maps_sum_kernel P Q hComm hZero
  have hPuSpec : T₁ (P u) = ν • P u := by
    rw [hCalc] at hPu
    have h := hInject (hPu.trans (map_zero M).symm)
    exact sub_eq_zero.mp h
  have hT₂u : T₂ u = (d*ν) • u+P u := by
    rw [hT₂]
    change d • T₁ u - U (T₁ u)+Q₁ u = (d*ν) • u+(Q₁ u-ν • U u)
    rw [hu,map_smul,smul_smul]
    abel
  rw [hT₂u,map_add,map_smul,hu,hPuSpec,smul_add,smul_smul,smul_smul,mul_comm (d*ν) ν]

end PeriodicAcoustic.Class69
