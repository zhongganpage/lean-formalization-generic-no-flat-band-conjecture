import PeriodicAcoustic.AxialSquareGap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The mode projections for a strongly continuous unitary flow with a scalar return. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Class197

def flowPhase (a : ℝ) : ℂ := Complex.exp ((a : ℂ)*Complex.I)

@[simp] theorem flowPhase_zero : flowPhase 0 = 1 := by simp [flowPhase]

theorem flowPhase_add (a b : ℝ) : flowPhase (a+b) = flowPhase a * flowPhase b := by
  simp only [flowPhase,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] theorem norm_flowPhase (a : ℝ) : ‖flowPhase a‖ = 1 := by
  simp [flowPhase,Complex.norm_exp,Complex.mul_re]

theorem flowPhase_two_pi_int (j : ℤ) : flowPhase (2*Real.pi*(j : ℝ)) = 1 := by
  unfold flowPhase
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  push_cast
  ring

def flowFrequency (T θ : ℝ) (j : ℤ) : ℝ := (2*Real.pi*(j : ℝ)+θ)/T

theorem flowFrequency_mul_period {T : ℝ} (hT : T ≠ 0) (θ : ℝ) (j : ℤ) :
    flowFrequency T θ j*T = 2*Real.pi*(j : ℝ)+θ :=
  div_mul_cancel₀ _ hT

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The return angle is the phase paired with the deck translation. -/
structure BlochReturnFlow (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T θ : ℝ) where
  action : ℝ → H ≃ₗᵢ[ℂ] H
  zero_apply : ∀ u, action 0 u = u
  add_apply : ∀ a b u, action (a+b) u = action a (action b u)
  continuous_apply : ∀ u, Continuous (fun a => action a u)
  return_apply : ∀ u, action T u = flowPhase θ • u

variable {T θ : ℝ} (U : BlochReturnFlow H T θ)

def flowOrbit (j : ℤ) (u : H) (a : ℝ) : H :=
  flowPhase (-(flowFrequency T θ j)*a) • U.action a u

theorem continuous_flowOrbit (j : ℤ) (u : H) : Continuous (flowOrbit U j u) := by
  unfold flowOrbit flowPhase
  exact (by fun_prop : Continuous (fun a : ℝ =>
    Complex.exp (((-(flowFrequency T θ j)*a : ℝ) : ℂ)*Complex.I))).smul (U.continuous_apply u)

theorem flowOrbit_periodic (hT : T ≠ 0) (j : ℤ) (u : H) :
    Function.Periodic (flowOrbit U j u) T := by
  intro a
  unfold flowOrbit
  rw [U.add_apply,U.return_apply,map_smul, mul_add, flowPhase_add]
  have hPhase : flowPhase (-(flowFrequency T θ j)*T) * flowPhase θ = 1 := by
    rw [← flowPhase_add,neg_mul,flowFrequency_mul_period hT]
    rw [show -(2*Real.pi*(j : ℝ)+θ)+θ = 2*Real.pi*((-j : ℤ) : ℝ) by push_cast; ring]
    exact flowPhase_two_pi_int (-j)
  rw [smul_smul,mul_assoc,hPhase,mul_one]

def flowProjection (j : ℤ) (u : H) : H := (T⁻¹ : ℝ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a

theorem norm_flowProjection_le (hT : 0 < T) (j : ℤ) (u : H) :
    ‖flowProjection U j u‖ ≤ ‖u‖ := by
  have hb : ∀ a ∈ Ι (0:ℝ) T, ‖flowOrbit U j u a‖ ≤ ‖u‖ := by
    intro a _
    simp [flowOrbit,norm_smul]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero,abs_of_pos hT] at hh
  rw [flowProjection,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hT.le)]
  calc
    _ ≤ T⁻¹*(‖u‖*T) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hT.le)
    _ = ‖u‖ := by field_simp [hT.ne']

variable [CompleteSpace H]

theorem flowProjection_eigen (hT : 0 < T) (j : ℤ) (u : H) (b : ℝ) :
    U.action b (flowProjection U j u) =
      flowPhase (flowFrequency T θ j*b) • flowProjection U j u := by
  let c := flowPhase (flowFrequency T θ j*b)
  have hp := flowOrbit_periodic U hT.ne' j u
  have hShift : (∫ a in (0:ℝ)..T, flowOrbit U j u (a+b)) =
      ∫ a in (0:ℝ)..T, flowOrbit U j u a := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T b]
    simpa only [zero_add] using hp.intervalIntegral_add_eq b 0
  have hAct (a : ℝ) : U.action b (flowOrbit U j u a) = c • flowOrbit U j u (a+b) := by
    unfold flowOrbit
    rw [map_smul,add_comm a b,U.add_apply,smul_smul,← flowPhase_add]
    congr 1
    congr 1
    ring
  have hInt : (∫ a in (0:ℝ)..T, U.action b (flowOrbit U j u a)) =
      c • ∫ a in (0:ℝ)..T, flowOrbit U j u a := by
    simp_rw [hAct]
    rw [intervalIntegral.integral_smul,hShift]
  have hIso := ((U.action b).toLinearIsometry).intervalIntegral_comp_comm (flowOrbit U j u)
    (a := (0:ℝ)) (b := T) (μ := volume)
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at hIso
  change U.action b (((T⁻¹ : ℝ) : ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a) =
    c • (((T⁻¹ : ℝ) : ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a)
  rw [map_smul,← hIso,hInt]
  exact smul_comm _ _ _

theorem flowProjection_eq_of_eigen (hT : 0 < T) (j : ℤ) (u : H)
    (hu : ∀ a : ℝ, U.action a u = flowPhase (flowFrequency T θ j*a) • u) :
    flowProjection U j u = u := by
  have hfun : flowOrbit U j u = fun _ => u := by
    funext a
    unfold flowOrbit
    rw [hu a,smul_smul,← flowPhase_add,neg_mul,neg_add_cancel,flowPhase_zero,one_smul]
  rw [flowProjection,hfun,intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hT.ne',one_smul]

theorem flowProjection_idempotent (hT : 0 < T) (j : ℤ) (u : H) :
    flowProjection U j (flowProjection U j u) = flowProjection U j u :=
  flowProjection_eq_of_eigen U hT j _ (flowProjection_eigen U hT j u)

/-- The exact period-average subsequently lifts to a bounded sign test on H¹. -/
def flowModeProjection (hT : 0 < T) (j : ℤ) : H →L[ℂ] H := by
  let L : H →ₗ[ℂ] H := {
    toFun := flowProjection U j
    map_add' := by
      intro u v
      have hEq (a : ℝ) : flowOrbit U j (u+v) a = flowOrbit U j u a+flowOrbit U j v a := by
        simp [flowOrbit,smul_add]
      unfold flowProjection
      simp_rw [hEq]
      rw [intervalIntegral.integral_add
        ((continuous_flowOrbit U j u).intervalIntegrable _ _)
        ((continuous_flowOrbit U j v).intervalIntegrable _ _),smul_add]
    map_smul' := by
      intro c u
      unfold flowProjection
      simp only [RingHom.id_apply,flowOrbit,map_smul]
      simp_rw [smul_comm (flowPhase _) c]
      rw [intervalIntegral.integral_smul,smul_comm] }
  refine L.mkContinuous 1 (fun u => ?_)
  change ‖flowProjection U j u‖ ≤ 1*‖u‖
  simpa only [one_mul] using norm_flowProjection_le U hT j u

omit [CompleteSpace H] in
@[simp] theorem flowModeProjection_apply (hT : 0 < T) (j : ℤ) (u : H) :
    flowModeProjection U hT j u = flowProjection U j u := rfl

omit [CompleteSpace H] in
theorem norm_flowModeProjection_le (hT : 0 < T) (j : ℤ) : ‖flowModeProjection U hT j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [flowModeProjection_apply,one_mul] using norm_flowProjection_le U hT j u

theorem periodic_antiperiodic_frequency_sq_gap {T : ℝ} (hT : T ≠ 0) (i j : ℤ) :
    Real.pi^2/T^2 ≤ |flowFrequency T 0 i ^ 2 - flowFrequency T Real.pi j ^ 2| := by
  have hp : 0 < T^2 := sq_pos_of_ne_zero hT
  have hi : (2*Real.pi*(i : ℝ)+0)^2 ∈ axialSquareValues 0 := ⟨i,rfl⟩
  have hj : (2*Real.pi*(j : ℝ)+Real.pi)^2 ∈ axialSquareValues Real.pi := ⟨j,rfl⟩
  rw [flowFrequency,flowFrequency, div_pow,div_pow,← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_iff_of_pos_right hp).2 (axialSquareValues_distance hi hj)

theorem periodic_antiperiodic_frequency_sq_ne {T : ℝ} (hT : T ≠ 0) (i j : ℤ) :
    flowFrequency T 0 i ^ 2 ≠ flowFrequency T Real.pi j ^ 2 := by
  intro h
  have hgap := periodic_antiperiodic_frequency_sq_gap hT i j
  rw [h,sub_self,abs_zero] at hgap
  exact (not_le_of_gt (div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_ne_zero hT))) hgap

end PeriodicAcoustic.Class197
