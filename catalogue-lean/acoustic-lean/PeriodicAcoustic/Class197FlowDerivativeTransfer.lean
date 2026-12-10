import PeriodicAcoustic.Class197FlowGenerator

/-! The strong derivative of any flow orbit acts diagonally on its modes. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Class197

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {T θ : ℝ} (U : BlochReturnFlow H T θ) (hT : 0 < T)

include hT in
theorem flowProjection_after_action (j : ℤ) (u : H) (b : ℝ) :
    flowProjection U j (U.action b u) = U.action b (flowProjection U j u) := by
  rw [flowProjection_eigen U hT j u b]
  let c := flowPhase (flowFrequency T θ j*b)
  have hOrbit (a : ℝ) : flowOrbit U j (U.action b u) a = c • flowOrbit U j u (a+b) := by
    unfold flowOrbit
    rw [←U.add_apply,smul_smul,←flowPhase_add]
    congr 1
    congr 1
    ring
  have hPeriod := flowOrbit_periodic U hT.ne' j u
  have hShift : (∫ a in (0:ℝ)..T, flowOrbit U j u (a+b)) =
      ∫ a in (0:ℝ)..T, flowOrbit U j u a := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm T b]
    simpa only [zero_add] using hPeriod.intervalIntegral_add_eq b 0
  change ((T⁻¹ : ℝ) : ℂ) • (∫ a in (0:ℝ)..T, flowOrbit U j (U.action b u) a) =
    c • (((T⁻¹ : ℝ) : ℂ) • ∫ a in (0:ℝ)..T, flowOrbit U j u a)
  simp_rw [hOrbit]
  rw [intervalIntegral.integral_smul, hShift]
  exact smul_comm _ _ _

include hT in
theorem flowProjection_of_strongDerivative (j : ℤ) (u du : H)
    (h : HasDerivAt (fun a => U.action a u) du 0) :
    flowProjection U j du =
      ((((flowFrequency T θ j : ℝ) : ℂ)*Complex.I) • flowProjection U j u) := by
  let P := flowModeProjection U hT j
  have hComp := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun a => flowProjection U j (U.action a u)) (flowProjection U j du) 0 at hComp
  simp_rw [flowProjection_after_action U hT j u] at hComp
  exact hComp.unique (hasDerivAt_flowProjection_zero U hT j u)

end PeriodicAcoustic.Class197
