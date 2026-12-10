import PeriodicAcoustic.Class47ParabolicTaylor
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Extract bivariate quadratic monomials from the formal power series
of an analytic complex-valued function of two real variables. -/

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace PeriodicAcoustic.Class47

/-- An analytic entry has the quadratic Taylor record used by the
parabolic Schur tests. Its constant and two linear terms are the value
and the two actual directional derivatives at the origin. -/
theorem exists_schurBivariateTaylor₂_of_analyticAt {f : ℝ × ℝ → ℂ}
    (hf : AnalyticAt ℝ f (0,0)) :
    ∃ T : SchurBivariateTaylor₂ f,
      T.constant = f (0,0) ∧ T.axial = fderiv ℝ f (0,0) (1,0) ∧
        T.transverse = fderiv ℝ f (0,0) (0,1) := by
  obtain ⟨p,hp⟩ := hf
  let X := ℝ × ℝ
  let axial : X := (1,0)
  let transverse : X := (0,1)
  let C := (continuousMultilinearCurryFin1 ℝ X ℂ).toLinearIsometry.toContinuousLinearMap
  let A := C (p 1)
  let B := C.comp (p 2).curryLeft
  have hA (x : X) : A x = p 1 (fun _ => x) := by
    change continuousMultilinearCurryFin1 ℝ X ℂ (p 1) x = _
    rw [continuousMultilinearCurryFin1_apply]
    congr 1
  have hB (x : X) : B x x = p 2 (fun _ => x) := by
    change continuousMultilinearCurryFin1 ℝ X ℂ ((p 2).curryLeft x) x = _
    rw [continuousMultilinearCurryFin1_apply,ContinuousMultilinearMap.curryLeft_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hZero (x : X) : p 0 (fun _ => x) = f (0,0) := hp.coeff_zero _
  have hPoint (x : X) : x = x.1 • axial+x.2 • transverse := by
    rcases x with ⟨s,t⟩
    change (s,t) = (s*1,s*0)+(t*0,t*1)
    simp
  have hP (x : X) : p.partialSum 3 x = f (0,0)+(x.1:ℂ)*A axial+
      (x.2:ℂ)*A transverse+(x.1:ℂ)^2*B axial axial+
      (x.1:ℂ)*(x.2:ℂ)*(B axial transverse+B transverse axial)+(x.2:ℂ)^2*B transverse transverse := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_one,hZero,← hA,← hB]
    rw [show A x = (x.1:ℂ)*A axial+(x.2:ℂ)*A transverse from by
      conv_lhs => rw [hPoint x]
      simp only [map_add,map_smul,Complex.real_smul]]
    rw [show B x x = B (x.1 • axial+x.2 • transverse) (x.1 • axial+x.2 • transverse) from
      congrArg (fun y => B y y) (hPoint x)]
    simp only [map_add,map_smul,add_apply,smul_apply,Complex.real_smul]
    ring
  refine ⟨⟨f (0,0),A axial,A transverse,B axial axial,B axial transverse+B transverse axial,
    B transverse transverse,?_⟩,rfl,?_,?_⟩
  · simp_rw [← hP]
    have h := (hp.isBigO_sub_partialSum_pow 3).trans_isLittleO
      (isLittleO_norm_pow_norm_pow (E' := X) (by decide : 2 < 3))
    change (fun y : X => f (0+y)-p.partialSum 3 y) =o[𝓝 (0 : X)] (fun y => ‖y‖^2) at h
    change (fun y : X => f y-p.partialSum 3 y) =o[𝓝 (0 : X)] (fun y => ‖y‖^2)
    simpa only [zero_add] using h
  · exact congrArg (fun P : X →L[ℝ] ℂ => P axial) hp.fderiv_eq.symm
  · exact congrArg (fun P : X →L[ℝ] ℂ => P transverse) hp.fderiv_eq.symm

end PeriodicAcoustic.Class47
