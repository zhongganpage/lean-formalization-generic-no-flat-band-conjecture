import PeriodicAcoustic.Class20JointDivision
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-! The reflected denominator stays nonzero on the explicit
quadratic-width complex reserve around the real momentum set. -/

noncomputable section

open Set Metric

namespace PeriodicAcoustic.Class20

/-- The holomorphic joint division follows on a complex neighborhood
of width μ²/(4L) from the real gap and an absolute derivative bound L
for the reflected denominator. -/
theorem exists_analyticJointDivision_on_complexReserve {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U R : Set H} {f D fReflect DReflect u : H → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hD : AnalyticOnNhd ℂ D U)
    (hFRef : AnalyticOnNhd ℂ fReflect U) (hDRef : AnalyticOnNhd ℂ DReflect U)
    (hu : AnalyticOnNhd ℂ u U)
    {μ L M : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hM : 0 ≤ M)
    (hReserve : ∀ x ∈ R, closedBall x (μ^2/(4*L)) ⊆ U)
    (hReal : ∀ x ∈ R, μ ≤ ‖f x‖+‖D x‖)
    (hReflect : ∀ x ∈ R, fReflect x = star (f x) ∧ DReflect x = star (D x))
    (hDeriv : ∀ x ∈ U, ‖fderiv ℂ (fun y => f y*fReflect y+D y*DReflect y) x‖ ≤ L)
    (hBound : ∀ x ∈ U, ‖fReflect x‖ ≤ M ∧ ‖DReflect x‖ ≤ M) :
    let V := thickening (μ^2/(4*L)) R
    ∃ S T : H → ℂ, AnalyticOnNhd ℂ S V ∧ AnalyticOnNhd ℂ T V ∧
      ∀ z ∈ V, D z*S z = -u z+f z*T z ∧
        ‖S z‖ ≤ (4*M/μ^2)*‖u z‖ ∧ ‖T z‖ ≤ (4*M/μ^2)*‖u z‖ := by
  intro V
  let den (z : H) := f z*fReflect z+D z*DReflect z
  let ρ := μ^2/(4*L)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hDen : AnalyticOnNhd ℂ den U := (hf.mul hFRef).add (hD.mul hDRef)
  have hVU : V ⊆ U := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_thickening_iff.mp hz
    exact hReserve x hx (mem_closedBall.mpr hzx.le)
  have hNear (z : H) (hz : z ∈ V) : ∃ x ∈ R, ‖den z-realJointDenominator (f x) (D x)‖ ≤ μ^2/4 := by
    obtain ⟨x,hx,hzx⟩ := mem_thickening_iff.mp hz
    have hX : x ∈ closedBall x ρ := mem_closedBall_self hρ.le
    have hZ : z ∈ closedBall x ρ := mem_closedBall.mpr hzx.le
    have hDiff : ∀ y ∈ closedBall x ρ, DifferentiableAt ℂ den y :=
      fun y hy => (hDen y (hReserve x hx hy)).differentiableAt
    have hD : ∀ y ∈ closedBall x ρ, ‖fderiv ℂ den y‖ ≤ L :=
      fun y hy => hDeriv y (hReserve x hx hy)
    have hDifference := (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le hDiff hD hX hZ
    have hRe : den x = realJointDenominator (f x) (D x) := by
      simp only [den,realJointDenominator,(hReflect x hx).1,(hReflect x hx).2]
    refine ⟨x,hx,?_⟩
    rw [← hRe]
    rw [dist_eq_norm] at hzx
    calc
      _ ≤ L*‖z-x‖ := hDifference
      _ ≤ L*ρ := mul_le_mul_of_nonneg_left hzx.le hL.le
      _ = μ^2/4 := by dsimp only [ρ]; field_simp [hL.ne']
  exact exists_analyticJointDivision (hf.mono hVU) (hD.mono hVU) (hFRef.mono hVU)
    (hDRef.mono hVU) (hu.mono hVU) hμ hM hReal hNear (fun z hz => hBound z (hVU hz))

end PeriodicAcoustic.Class20
