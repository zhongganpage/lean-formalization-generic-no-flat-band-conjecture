import PeriodicAcoustic.AnalyticImplicitCluster
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The analytic zero surface of a radial pivot with vanishing tangent derivative. -/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace PeriodicAcoustic.Remark154

private def realScaling (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun x => c*x
      invFun := fun x => c⁻¹*x
      left_inv := fun x => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := fun x => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      map_add' := fun x y => mul_add c x y
      map_smul' := fun r x => by simp only [smul_eq_mul, RingHom.id_apply]; ring }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem exists_analytic_zero_surface (g : (ℝ × ℝ) × ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (h0 : g (0,0) = 0) (ha : AnalyticAt ℝ g (0,0))
    (hg : HasFDerivAt g
      (((0 : (ℝ × ℝ) →L[ℝ] ℝ).coprod (realScaling c hc).toContinuousLinearMap)) (0,0)) :
    ∃ R : ℝ × ℝ → ℝ, R 0 = 0 ∧ AnalyticAt ℝ R 0 ∧
      (∀ᶠ y in 𝓝 0, g (y, R y) = 0) ∧
      (∀ᶠ p in 𝓝 (0,0), g p = 0 → p.2 = R p.1) ∧
      (R =O[𝓝 0] fun y => ‖y‖ ^ 2) := by
  obtain ⟨R, hR0, hA, hgraph, huniq⟩ := exists_analytic_implicit_cluster g (0 : ℝ × ℝ)
    (0 : ℝ) ha 0 (realScaling c hc) hg
  rw [h0] at hgraph huniq
  refine ⟨R, hR0, hA, hgraph, huniq, ?_⟩
  let X := ℝ × ℝ
  let D : X →L[ℝ] ℝ := fderiv ℝ R (0 : X)
  have hR : HasFDerivAt R D (0 : X) := hA.differentiableAt.hasFDerivAt
  have hp := (hasFDerivAt_id (0 : X)).prodMk hR
  have hg' : HasFDerivAt g
      ((0 : X →L[ℝ] ℝ).coprod (realScaling c hc).toContinuousLinearMap) ((fun y => (y, R y)) 0) := by
    simpa only [hR0] using hg
  have hcomp := hg'.comp (0 : X) hp
  have hgraph' : (fun y : X => g (y, R y)) =ᶠ[𝓝 (0 : X)] (fun _ : X => (0 : ℝ)) := by
    exact hgraph
  have hconst : HasFDerivAt (fun y : X => g (y,R y)) 0 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : X)).congr_of_eventuallyEq hgraph'
  have hD : D = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    have hn := congrArg (fun T : X →L[ℝ] ℝ => T y) (hcomp.unique hconst)
    change (0 : X →L[ℝ] ℝ) y + c * D y = (0 : X →L[ℝ] ℝ) y at hn
    simp only [zero_apply, zero_add] at hn
    exact (mul_eq_zero.mp hn).resolve_left hc
  obtain ⟨p,hp⟩ := hA
  have hP (x : X) : p.partialSum 2 x = 0 := by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
    have h1 : p 1 (fun _ : Fin 1 => x) = D x := by
      have h' : D x = continuousMultilinearCurryFin1 ℝ X ℝ (p 1) x :=
        congrArg (fun d : X →L[ℝ] ℝ => d x) hp.fderiv_eq
      rw [continuousMultilinearCurryFin1_apply] at h'
      convert h'.symm using 2
      funext i
      fin_cases i
      rfl
    rw [hp.coeff_zero, hR0, h1, hD, zero_apply, add_zero]
  simpa only [zero_add, hP, sub_zero] using hp.isBigO_sub_partialSum_pow 2


end PeriodicAcoustic.Remark154
