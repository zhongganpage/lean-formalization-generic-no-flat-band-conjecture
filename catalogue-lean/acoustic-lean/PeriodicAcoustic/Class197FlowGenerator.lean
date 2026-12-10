import PeriodicAcoustic.Class197FlowModes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The derivative on each mode and the closed square-frequency set. -/

noncomputable section

open Set
open scoped Topology

namespace PeriodicAcoustic.Class197

private theorem flowPhase_hasDerivAt (ω a : ℝ) :
    HasDerivAt (fun t : ℝ => flowPhase (ω*t)) ((ω : ℂ)*Complex.I*flowPhase (ω*a)) a := by
  let c := (ω : ℂ)*Complex.I
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 a :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)
  have hlin := hr.mul_const c
  have h := (Complex.hasDerivAt_exp ((a : ℂ)*c)).hasFDerivAt.restrictScalars ℝ
  have hh := h.comp_hasDerivAt a hlin
  have hArg (t : ℝ) : (t : ℂ)*c = ((ω*t : ℝ) : ℂ)*Complex.I := by
    unfold c
    push_cast
    ring
  change HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ)*c))
    ((ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((a : ℂ)*c)))) (1*c)) a at hh
  have hValue : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((a : ℂ)*c)))) (1*c) =
        c*flowPhase (ω*a) := by
    change (1*c)*Complex.exp ((a : ℂ)*c) = _
    rw [one_mul,hArg,flowPhase]
  rw [hValue] at hh
  simpa only [hArg,flowPhase,c] using hh

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ)

/-- The strong derivative exists on each projected vector and has the
frequency forced by the deck return. -/
theorem hasDerivAt_flowProjection_zero (hT : 0 < T) (j : ℤ) (u : H) :
    HasDerivAt (fun a => U.action a (flowProjection U j u))
      ((((flowFrequency T θ j : ℝ) : ℂ)*Complex.I) • flowProjection U j u) 0 := by
  rw [show (fun a : ℝ => U.action a (flowProjection U j u)) =
      (fun a => flowPhase (flowFrequency T θ j*a) • flowProjection U j u) from
        funext (flowProjection_eigen U hT j u)]
  simpa only [mul_zero,flowPhase_zero,mul_one] using
    (flowPhase_hasDerivAt (flowFrequency T θ j) 0).smul_const (flowProjection U j u)

theorem flowProjection_generator (hT : 0 < T) (j : ℤ) (u : H) :
    -Complex.I • deriv (fun a => U.action a (flowProjection U j u)) 0 =
      ((flowFrequency T θ j : ℝ) : ℂ) • flowProjection U j u := by
  rw [(hasDerivAt_flowProjection_zero U hT j u).deriv,smul_smul]
  congr 1
  calc
    _ = -(((flowFrequency T θ j : ℝ) : ℂ)*(Complex.I^2)) := by ring
    _ = _ := by rw [Complex.I_sq,mul_neg_one,neg_neg]

omit [CompleteSpace H] in
theorem flow_generator_form_of_strong_derivative (u : H) (du : H)
    (h : HasDerivAt (fun a => U.action a u) du 0) :
    ‖-Complex.I • deriv (fun a => U.action a u) 0‖ ^ 2 = ‖du‖ ^ 2 := by
  rw [h.deriv,norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem flowSquareValues_isClosed {T : ℝ} (hT : T ≠ 0) (θ : ℝ) :
    IsClosed (Set.range (fun j : ℤ => flowFrequency T θ j ^ 2)) := by
  have hMul (j : ℤ) : flowFrequency T θ j ^ 2*T^2 = (2*Real.pi*(j : ℝ)+θ)^2 := by
    rw [← mul_pow,flowFrequency_mul_period hT]
  have hSet : Set.range (fun j : ℤ => flowFrequency T θ j ^ 2) =
      (fun x : ℝ => x*T^2) ⁻¹' axialSquareValues θ := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j,(hMul j).symm⟩
    · rintro ⟨j,hj⟩
      exact ⟨j,mul_right_cancel₀ (pow_ne_zero _ hT) ((hMul j).trans hj)⟩
  rw [hSet]
  exact (axialSquareValues_isClosed θ).preimage (continuous_id.mul continuous_const)

end PeriodicAcoustic.Class197
