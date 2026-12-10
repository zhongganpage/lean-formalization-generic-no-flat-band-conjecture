import PeriodicAcoustic.Class20ParameterHolomorphicAlgebra
import Mathlib.Analysis.Complex.Schwarz

/-! The supremum estimate for a Riccati correction also bounds the
axial and transverse derivatives on every smaller parameter ball. -/

open Metric Set

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The Fréchet derivative of an algebra element is bounded on any
interior ball by its supremum norm divided by the ball radius, up to two. -/
theorem norm_fderiv_parameterDomainExtension_le
    {U : Set H} {d : H} {hShift : ∀ x ∈ U, x+d ∈ U}
    (f : parameterHolomorphicAlgebra U d hShift)
    {x : H} {ρ : ℝ} (hρ : 0 < ρ) (hBall : ball x ρ ⊆ U) :
    ‖fderiv ℂ (parameterDomainExtension f.val) x‖ ≤ (2*‖f‖)/ρ := by
  let F := parameterDomainExtension f.val
  have hF : DifferentiableOn ℂ F (ball x ρ) := f.property.1.mono hBall
  have hNorm (y : H) (hy : y ∈ ball x ρ) : ‖F y‖ ≤ ‖f‖ := by
    change ‖parameterDomainExtension f.val y‖ ≤ ‖f‖
    rw [parameterDomainExtension_apply_mem _ (hBall hy)]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨y,hBall hy⟩
  have hMap : MapsTo F (ball x ρ) (closedBall (F x) (2*‖f‖)) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans ((add_le_add (hNorm y hy) (hNorm x (mem_ball_self hρ))).trans_eq
      (by ring))
  exact Complex.norm_fderiv_le_div_of_mapsTo_ball hF hMap hρ

/-- An O(h) joint Riccati correction has an O(h) derivative on fixed
smaller parameter balls. -/
theorem norm_fderiv_parameterRiccatiCorrection_le
    {U : Set H} {d : H} {hShift : ∀ x ∈ U, x+d ∈ U}
    (r v : parameterHolomorphicAlgebra U d hShift)
    {x : H} {ρ c M h : ℝ} (hρ : 0 < ρ) (hBall : ball x ρ ⊆ U)
    (hCorrection : ‖r-v‖ ≤ 2*(1/(2*c))*M*h) :
    ‖fderiv ℂ (parameterDomainExtension (r-v).val) x‖ ≤
      (4*(1/(2*c))*M*h)/ρ := by
  refine (norm_fderiv_parameterDomainExtension_le (r-v) hρ hBall).trans ?_
  apply div_le_div_of_nonneg_right _ hρ.le
  calc
    2*‖r-v‖ ≤ 2*(2*(1/(2*c))*M*h) :=
      mul_le_mul_of_nonneg_left hCorrection (by norm_num)
    _ = _ := by ring

end PeriodicAcoustic.Class20