import PeriodicAcoustic.AnalyticImplicitCluster
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Dependence of the two separated equations on their laws, and their
local solution on a supplied nonturning analytic branch. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace PeriodicAcoustic.Remark079

private theorem integral_eq_of_same_law {V : Type*} [MeasurableSpace V]
    (μ ν : Measure V) (a b : V → ℝ) (ha : Measurable a) (hb : Measurable b)
    (h : Measure.map a μ = Measure.map b ν) (g : ℝ → ℂ) (hg : Measurable g) :
    (∫ v, g (a v) ∂μ) = ∫ v, g (b v) ∂ν := by
  calc
    _ = ∫ x, g x ∂(Measure.map a μ) := (integral_map ha.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂(Measure.map b ν) := by rw [h]
    _ = _ := integral_map hb.aemeasurable hg.aestronglyMeasurable

/-- Both equations in Class 344 use only their separate weighted laws.
The coordinate (q.1) is the separation constant and (q.2) the energy. -/
theorem separated_action_integrals_eq_of_laws {W V : Type*}
    [MeasurableSpace W] [MeasurableSpace V]
    (μ μ' : Measure W) (ν ν' : Measure V) (f f' : W → ℝ) (A A' : V → ℝ)
    (hf : Measurable f) (hf' : Measurable f') (hA : Measurable A) (hA' : Measurable A')
    (hxf : Measure.map f μ = Measure.map f' μ') (hzA : Measure.map A ν = Measure.map A' ν')
    (rootX rootZ : ℂ → ℂ) (hX : Measurable rootX) (hZ : Measurable rootZ) (ε I E : ℂ) :
    ((∫ w, rootX (I+ε*E*(f w : ℂ)) ∂μ), (∫ v, rootZ (E-(A v : ℂ)*I) ∂ν)) =
      ((∫ w, rootX (I+ε*E*(f' w : ℂ)) ∂μ'), (∫ v, rootZ (E-(A' v : ℂ)*I) ∂ν')) := by
  apply Prod.ext
  · exact integral_eq_of_same_law μ μ' f f' hf hf' hxf
      (fun t => rootX (I+ε*E*(t : ℂ))) (hX.comp (by fun_prop))
  · exact integral_eq_of_same_law ν ν' A A' hA hA' hzA
      (fun t => rootZ (E-(t : ℂ)*I)) (hZ.comp (by fun_prop))

/-- The separated momenta solve the precise angular eikonal equation
once the two square-root branches have been selected. -/
theorem separated_angular_eikonal {A D f ε I E Pₓ P_z : ℂ}
    (hden : 1+ε*A*f ≠ 0) (hX : Pₓ^2 = I+ε*E*f) (hZ : D*P_z^2 = E-A*I) :
    (A*Pₓ^2+D*P_z^2)/(1+ε*A*f) = E := by
  rw [hX,hZ]
  apply (div_eq_iff hden).mpr
  ring

/-- The triangular derivative at the unperturbed separated branch. -/
def separatedBranchJacobian (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) where
  toLinearEquiv :=
    { toFun := fun q => (a*q.1,c*q.1+b*q.2)
      invFun := fun y => (y.1/a,(y.2-c*(y.1/a))/b)
      left_inv := fun q => by
        apply Prod.ext
        · exact mul_div_cancel_left₀ _ ha
        · dsimp
          rw [mul_div_cancel_left₀ _ ha,add_sub_cancel_left,mul_div_cancel_left₀ _ hb]
      right_inv := fun y => by
        apply Prod.ext
        · exact mul_div_cancel₀ y.1 ha
        · dsimp
          rw [mul_div_cancel₀ (y.2-c*(y.1/a)) hb,add_sub_cancel]
      map_add' := fun p q => by apply Prod.ext <;> dsimp <;> ring
      map_smul' := fun r q => by
        apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring }
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := (continuous_fst.div_const a).prodMk
    ((continuous_snd.sub (continuous_const.mul (continuous_fst.div_const a))).div_const b)

/-- The local analytic separated actions exist under the analytic branch
and triangular derivative inputs specified in Class 344. -/
theorem exists_local_separated_actions {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [CompleteSpace P] (F : P × (ℂ × ℂ) → ℂ × ℂ) (p : P) (q : ℂ × ℂ)
    (hF : AnalyticAt ℂ F (p,q)) (h0 : F (p,q) = 0)
    (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : HasFDerivAt (fun r => F (p,r)) (separatedBranchJacobian a b c ha hb).toContinuousLinearMap q) :
    ∃ R : P → ℂ × ℂ, R p = q ∧ AnalyticAt ℂ R p ∧
      (∀ᶠ s in 𝓝 p, F (s,R s) = 0) ∧
      ∀ᶠ v in 𝓝 (p,q), F v = 0 → v.2 = R v.1 := by
  simpa only [h0] using exists_analytic_implicit_of_slice F p q hF
    (separatedBranchJacobian a b c ha hb) hD


end PeriodicAcoustic.Remark079
