import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

/-! The exterior perturbation bound used for the eight-row lift. -/

noncomputable section

namespace PeriodicAcoustic.Class63

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The bounded inverse of the free exterior may be composed with the
bounded material perturbation before inversion. This value-space
equation also applies when the original free operator is unbounded. -/
theorem exists_exterior_inverse_of_detuning (B V : X →L[ℂ] X) {Δ C : ℝ}
    (hBV : ‖B‖ ≤ Δ⁻¹) (hV : ‖V‖ ≤ C) (hDetuning : C < Δ) :
    ∃ N : X →L[ℂ] X, ‖N‖ ≤ (Δ-C)⁻¹ ∧
      (∀ f, N f = B (f-V (N f))) ∧
      (∀ f u, u = B (f-V u) → u = N f) := by
  have hC : 0 ≤ C := (norm_nonneg V).trans hV
  have hΔ : 0 < Δ := hC.trans_lt hDetuning
  let Q := V.comp B
  have hQ : ‖Q‖ < 1 := calc
    _ ≤ ‖V‖*‖B‖ := V.opNorm_comp_le B
    _ ≤ C*Δ⁻¹ := mul_le_mul hV hBV (norm_nonneg _) hC
    _ = C/Δ := by rw [div_eq_mul_inv]
    _ < _ := (div_lt_one hΔ).mpr hDetuning
  let K : X →L[ℂ] X := 1+Q
  have hK : IsUnit K := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -Q) (by rwa [norm_neg])
    simpa only [K,sub_neg_eq_add] using h
  let Y := Ring.inverse K
  let N := B.comp Y
  have hY (f : X) : Y f+V (B (Y f)) = f :=
    congrArg (fun T : X →L[ℂ] X => T f) (Ring.mul_inverse_cancel K hK)
  have hY' (f : X) : Y (f+V (B f)) = f :=
    congrArg (fun T : X →L[ℂ] X => T f) (Ring.inverse_mul_cancel K hK)
  refine ⟨N,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_nonneg.mpr hDetuning.le))
    intro f
    change ‖B (Y f)‖ ≤ (Δ-C)⁻¹*‖f‖
    have hBase : Δ*‖B (Y f)‖ ≤ ‖Y f‖ := by
      apply (le_inv_mul_iff₀ hΔ).mp
      exact (B.le_opNorm (Y f)).trans (mul_le_mul_of_nonneg_right hBV (norm_nonneg _))
    have hPert : ‖Y f‖ ≤ ‖f‖+C*‖B (Y f)‖ := calc
      _ = ‖f-V (B (Y f))‖ := congrArg norm (eq_sub_of_add_eq (hY f))
      _ ≤ ‖f‖+‖V (B (Y f))‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl ((V.le_opNorm (B (Y f))).trans
        (mul_le_mul_of_nonneg_right hV (norm_nonneg _)))
    apply (le_inv_mul_iff₀ (sub_pos.mpr hDetuning)).mpr
    nlinarith only [hBase,hPert]
  · intro f
    exact congrArg B (eq_sub_of_add_eq (hY f))
  · intro f u hu
    have hy : (f-V u)+V (B (f-V u)) = f := by rw [← hu,sub_add_cancel]
    change u = B (Y f)
    rw [← hy,hY']
    exact hu

end PeriodicAcoustic.Class63
