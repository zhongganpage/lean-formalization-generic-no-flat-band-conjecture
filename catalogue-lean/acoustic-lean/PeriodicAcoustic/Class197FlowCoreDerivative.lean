import PeriodicAcoustic.Class197FlowModes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The strong derivative transfers from a dense Sobolev core by integration. -/

noncomputable section

open MeasureTheory Set
open scoped Interval Topology

namespace PeriodicAcoustic.Class197

variable {B H : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ)

omit [CompleteSpace H] in
private theorem flowOrbit_derivative_at (u du : H)
    (h : HasDerivAt (fun a => U.action a u) du 0) (t : ℝ) :
    HasDerivAt (fun a => U.action a u) (U.action t du) t := by
  let A := (U.action t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hA := A.hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun a => U.action t (U.action a u)) (U.action t du) 0 at hA
  have hShift : HasDerivAt (fun a : ℝ => a-t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hAt : HasDerivAt (fun a => U.action t (U.action a u)) (U.action t du) (t-t) := by
    simpa only [sub_self] using hA
  have hh := hAt.scomp (h := fun a : ℝ => a-t) t hShift
  have hEq : (fun a : ℝ => U.action t (U.action (a-t) u)) = fun a => U.action a u := by
    funext a
    rw [←U.add_apply,show t+(a-t) = a by ring]
  simpa only [Function.comp_def,one_smul,hEq] using hh

private def flowTimeIntegral (t : ℝ) : H →L[ℂ] H := by
  let A : H →ₗ[ℂ] H := {
    toFun := fun u => ∫ a in (0:ℝ)..t, U.action a u
    map_add' := by
      intro u v
      simp only [map_add]
      rw [intervalIntegral.integral_add ((U.continuous_apply u).intervalIntegrable _ _)
        ((U.continuous_apply v).intervalIntegrable _ _)]
    map_smul' := by
      intro c u
      simp only [RingHom.id_apply,map_smul]
      rw [intervalIntegral.integral_smul] }
  refine A.mkContinuous |t| (fun u => ?_)
  change ‖∫ a in (0:ℝ)..t, U.action a u‖ ≤ |t| * ‖u‖
  have hu : ∀ a ∈ Ι (0:ℝ) t, ‖U.action a u‖ ≤ ‖u‖ := by
    intro a _
    rw [(U.action a).norm_map]
  simpa only [sub_zero,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const hu

/-- Boundedness of the directional derivative map in the Sobolev norm
extends the strong derivative from smooth sections to the whole form domain. -/
theorem hasDerivAt_flow_of_denseCore (ι D : B →L[ℂ] H) (core : Set B) (hDense : Dense core)
    (hCore : ∀ u ∈ core, HasDerivAt (fun a => U.action a (ι u)) (D u) 0) (u : B) :
    HasDerivAt (fun a => U.action a (ι u)) (D u) 0 := by
  have hFTC (t : ℝ) (v : B) (hv : v ∈ core) :
      ∫ a in (0:ℝ)..t, U.action a (D v) = U.action t (ι v)-ι v := by
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a (_ : a ∈ Set.uIcc (0:ℝ) t) => flowOrbit_derivative_at U (ι v) (D v) (hCore v hv) a)
      ((U.continuous_apply (D v)).intervalIntegrable _ _)
    simpa only [U.zero_apply] using hh
  have hAll (t : ℝ) : U.action t (ι u)-ι u = ∫ a in (0:ℝ)..t, U.action a (D u) := by
    let S : Set B := {v | U.action t (ι v)-ι v = flowTimeIntegral U t (D v)}
    have hClosed : IsClosed S :=
      isClosed_eq (((U.action t).continuous.comp ι.continuous).sub ι.continuous)
        ((flowTimeIntegral U t).continuous.comp D.continuous)
    have hSub : core ⊆ S := by
      intro v hv
      change U.action t (ι v)-ι v = ∫ a in (0:ℝ)..t, U.action a (D v)
      exact (hFTC t v hv).symm
    exact closure_minimal hSub hClosed (hDense u)
  have hC := U.continuous_apply (D u)
  have hDeriv := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 0)
    hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  rw [show (fun a => U.action a (ι u)) = (fun a => (∫ s in (0:ℝ)..a, U.action s (D u))+ι u) from
    funext fun a => sub_eq_iff_eq_add.mp (hAll a)]
  simpa only [U.zero_apply] using hDeriv.add_const (ι u)

end PeriodicAcoustic.Class197
