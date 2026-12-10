import PeriodicAcoustic.AnalyticImplicitCluster
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-! An analytic eigenvector and eigenvalue at a simple reducing
crossing, with its central scalar coordinate fixed throughout. -/

noncomputable section

open Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

private theorem analyticAt_operator_apply
    {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : Z → X →L[ℂ] Y} {v : Z → X} {z : Z}
    (hT : AnalyticAt ℂ T z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun t => T t (v t)) z := by
  let L : (X →L[ℂ] Y) →L[ℂ] X →L[ℂ] Y := (ContinuousLinearMap.apply ℂ Y).flip
  exact (L.analyticAt_bilinear (T z,v z)).comp
    (f := fun t => (T t,v t)) (hT.prod hv)

/-- Analytic block data with a reducing one-dimensional eigenspace and
invertible exterior have an analytic simple eigenpair. The eigenvector
has the exact scalar component (1) and the matched graph component. -/
theorem exists_analytic_simple_eigenpair_of_blocks
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (A : ℂ → ℂ →L[ℂ] ℂ) (B : ℂ → Y →L[ℂ] ℂ) (C : ℂ → ℂ →L[ℂ] Y)
    (D : ℂ → Y →L[ℂ] Y) (s μ : ℂ)
    (hA : AnalyticAt ℂ A s) (hB : AnalyticAt ℂ B s)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s)
    (hA₀ : A s 1 = μ) (hB₀ : B s = 0) (hC₀ : C s = 0)
    (hUnit : IsUnit (D s-μ • ContinuousLinearMap.id ℂ Y)) :
    ∃ energy : ℂ → ℂ, ∃ w : ℂ → Y,
      energy s = μ ∧ w s = 0 ∧ AnalyticAt ℂ energy s ∧ AnalyticAt ℂ w s ∧
      ∀ᶠ z in 𝓝 s, A z 1+B z (w z) = energy z ∧
        C z 1+D z (w z) = energy z • w z := by
  let F (p : ℂ × Y) : Y := C p.1 1+D p.1 p.2-(A p.1 1+B p.1 p.2) • p.2
  have hfst : AnalyticAt ℂ (fun p : ℂ × Y => p.1) (s,0) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun p : ℂ × Y => p.2) (s,0) := analyticAt_snd
  have hF : AnalyticAt ℂ F (s,0) :=
    ((analyticAt_operator_apply (hC.comp hfst) analyticAt_const).add
      (analyticAt_operator_apply (hD.comp hfst) hsnd)).sub
      (((analyticAt_operator_apply (hA.comp hfst) analyticAt_const).add
        (analyticAt_operator_apply (hB.comp hfst) hsnd)).fun_smul hsnd)
  let S : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofUnit hUnit.unit
  have hS : S.toContinuousLinearMap = D s-μ • ContinuousLinearMap.id ℂ Y := hUnit.unit_spec
  have hSlice : (fun y : Y => F (s,y)) = S := by
    funext y
    change C s 1+D s y-(A s 1+B s y) • y = S.toContinuousLinearMap y
    rw [hA₀,hB₀,hC₀,hS]
    simp [sub_apply,smul_apply]
  obtain ⟨w,hw₀,hw,hEq,_⟩ := exists_analytic_implicit_of_slice F s 0 hF S
    (by rw [hSlice]; exact S.toContinuousLinearMap.hasFDerivAt)
  let energy (z : ℂ) := A z 1+B z (w z)
  have hz : F (s,0) = 0 := by simp [F,hC₀]
  refine ⟨energy,w,by simp [energy,hA₀,hw₀],hw₀,?_,hw,?_⟩
  · exact (analyticAt_operator_apply hA analyticAt_const).add (analyticAt_operator_apply hB hw)
  · filter_upwards [hEq] with z hz'
    refine ⟨rfl,sub_eq_zero.mp ?_⟩
    change F (z,w z) = 0
    exact hz'.trans hz

end PeriodicAcoustic.Class47
