import PeriodicAcoustic.AnalyticImplicitCluster
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-! Quantitative motion of a real shell probe from its two-component optical Jacobian. -/

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace PeriodicAcoustic.Remark098

abbrev Tilt := ℝ × ℝ

/-- In real and imaginary coordinates the two nonzero frozen diagonal entries are invertible. -/
def diagonalJacobian (d e : ℝ) (hd : d ≠ 0) (he : e ≠ 0) : Tilt ≃L[ℝ] Tilt where
  toLinearEquiv :=
    { toFun := fun x => (d*x.1,e*x.2)
      invFun := fun x => (d⁻¹*x.1,e⁻¹*x.2)
      left_inv := fun x => by
        apply Prod.ext <;> dsimp <;> rw [← mul_assoc,inv_mul_cancel₀ (by assumption),one_mul]
      right_inv := fun x => by
        apply Prod.ext <;> dsimp <;> rw [← mul_assoc,mul_inv_cancel₀ (by assumption),one_mul]
      map_add' := fun x y => by apply Prod.ext <;> dsimp <;> ring
      map_smul' := fun c x => by apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring }
  continuous_toFun := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  continuous_invFun := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

theorem analytic_tilt_probe (F : Tilt × Tilt → Tilt) (p₀ : Tilt) {d e : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (h0 : F (0,p₀) = 0) (hF : AnalyticAt ℝ F (0,p₀))
    (hD : HasFDerivAt (fun p => F (0,p)) (diagonalJacobian d e hd he).toContinuousLinearMap p₀) :
    ∃ p : Tilt → Tilt, ∃ C : ℝ, 0 < C ∧ p 0 = p₀ ∧ AnalyticAt ℝ p 0 ∧
      ∀ᶠ t in 𝓝 (0 : Tilt), F (t,p t) = 0 ∧ ‖p t-p₀‖ ≤ C*(|t.1|+|t.2|) := by
  obtain ⟨p,hp₀,hp,hgraph,_⟩ := exists_analytic_implicit_of_slice F (0 : Tilt) p₀ hF _ hD
  obtain ⟨C,hC,hbound⟩ := hp.differentiableAt.isBigO_sub.exists_pos
  rw [h0] at hgraph
  refine ⟨p,C,hC,hp₀,hp,?_⟩
  filter_upwards [hgraph,hbound.bound] with t ht hb
  refine ⟨ht,?_⟩
  rw [hp₀,sub_zero] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))

theorem analytic_probe_eval_bigO (p : Tilt → Tilt) (hp : AnalyticAt ℝ p 0)
    (G : Tilt × Tilt → ℂ) (hG : AnalyticAt ℝ G (0,p 0)) :
    ∃ C > 0, ∀ᶠ t in 𝓝 (0 : Tilt), ‖G (t,p t)-G (0,p 0)‖ ≤ C*(|t.1|+|t.2|) := by
  have hp' : AnalyticAt ℝ (fun t : Tilt => (t,p t)) 0 := analyticAt_id.prod hp
  have hA : AnalyticAt ℝ (fun t => G (t,p t)) 0 := hG.comp (f := fun t => (t,p t)) hp'
  obtain ⟨C,hC,hbound⟩ := hA.differentiableAt.isBigO_sub.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound.bound] with t ht
  rw [sub_zero] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))


end PeriodicAcoustic.Remark098
