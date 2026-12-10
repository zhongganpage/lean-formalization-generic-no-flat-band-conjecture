import PeriodicAcoustic.Class20ExactStageResidual
import PeriodicAcoustic.Class20StageLoss

/-! The actual transformed vectors remain nonzero. Each stage error
pays only for the later similarities and right factors. -/

noncomputable section

open Finset
open scoped BigOperators

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [Nontrivial H]

def normalFormStageVector
    (S T : ℕ → H →L[ℂ] H) (h : ℝ) (v : H) : ℕ → H
  | 0 => v
  | j+1 => (1+T j) (NormedSpace.exp (-((h : ℂ)⁻¹ • S j)) (normalFormStageVector S T h v j))

theorem transformedVector_residual_le_of_stageApproximation
    (A S T : ℕ → H →L[ℂ] H) (v : H) (hv : v ≠ 0)
    (N : ℕ) (h C aMin : ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (hT : ∀ j < N, ‖T j‖ ≤ 1/2)
    (hApprox : ∀ j < N, ‖A (j+1)-exactNormalFormStage (A j) (S j) (T j) h‖ ≤ C*Real.exp (-a j/h))
    (hTail : ∀ j < N, ∑ k ∈ Ico (j+1) N, 2*(‖S k‖+‖T k‖) ≤ a j/2)
    (hMin : ∀ j < N, aMin ≤ a j) :
    let V := normalFormStageVector S T h v
    V N ≠ 0 ∧ ‖A N (V N)‖/‖V N‖ ≤
      Real.exp ((∑ j ∈ range N, 2*(‖S j‖+‖T j‖))/h)*(‖A 0 v‖/‖v‖) +
        (N : ℝ)*C*Real.exp (-aMin/(2*h)) := by
  intro V
  let r (j : ℕ) := ‖A j (V j)‖/‖V j‖
  let σ (j : ℕ) := 2*(‖S j‖+‖T j‖)
  have hStage (j : ℕ) (hj : j < N) (hV : V j ≠ 0) :
      V (j+1) ≠ 0 ∧ r (j+1) ≤ Real.exp (σ j/h)*r j+C*Real.exp (-a j/h) :=
    relativeResidual_le_of_exactNormalFormApproximation (A j) (A (j+1)) (S j) (T j)
      h _ hh hh₁ (hT j hj) (hApprox j hj) (V j) hV
  have hVj (j : ℕ) : j ≤ N → V j ≠ 0 := by
    induction j with
    | zero => exact fun _ => hv
    | succ j ih =>
      intro hj
      exact (hStage j hj (ih (Nat.le_of_succ_le hj))).1
  refine ⟨hVj N le_rfl,?_⟩
  have hStep (j : ℕ) (hj : j < N) : r (j+1) ≤ Real.exp (σ j/h)*r j+C*Real.exp (-a j/h) :=
    (hStage j hj (hVj j hj.le)).2
  exact relativeResidual_le_of_initial_and_stageErrors r σ a N hh hC hStep hTail hMin

end PeriodicAcoustic.Class20
