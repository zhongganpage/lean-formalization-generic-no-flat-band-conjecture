import PeriodicAcoustic.Class66CoefficientCloseness
import PeriodicAcoustic.Class66GaugePotentialBound

/-! Quantitative material and bounded potential errors in the
matched divided signed form. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class66

open Class39 Class60

attribute [local instance] circleHaarMeasureSpace

theorem exists_matchedCoefficient_signedError_budget (a c θ₀ A : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) (hA : 0 ≤ A) (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (α αref : Cell → ℝ) (γ d : ℝ), 0 ≤ γ → γ ≤ 1 → (∀ x, 0 ≤ α x) →
        SmoothPeriodicScalar (fun x => (α x : ℂ)) → SmoothPeriodicScalar (fun x => (αref x : ℂ)) →
        AxialDerivativesBounded 4 A α → AxialDerivativesBounded 4 d (α-αref) →
        let r := fun x => matchedAxialCoefficient (α x) γ-αref x
        ∃ hC : Continuous r, ∀ (θ : ℝ), θ₀ ≤ θ → ∀ (J : Finset ℤ) (f : CellL2),
          |matchedSignedAxialPairing a θ₀ θ J (fun n m => inner ℂ (axialL2Projection n f)
              (Class43.axialProfileMultiplier r hC (axialL2Projection m f)))| ≤
            K₁*(d+γ*K₂) * ∑ n ∈ J, |axialMomentum a n| * ‖axialL2Projection n f‖^2 := by
  obtain ⟨K₁,hK₁,hW⟩ := exists_axialSliceEnvelope_weighted_budget c θ₀ hc hθ₀
  obtain ⟨K₂,hK₂,hB⟩ := exists_matchedAxialCoefficient_derivative_budget 4 A hA
  refine ⟨K₁,K₂,hK₁,hK₂, ?_⟩
  intro α αref γ d hγ hγ₁ hα₀ hα href hαB hDiff
  dsimp only
  obtain ⟨hr, hBudget⟩ := hB α αref γ d hγ hγ₁ hα₀ hα href hαB hDiff
  let r := fun x => matchedAxialCoefficient (α x) γ-αref x
  have hcR : Continuous r := Complex.continuous_re.comp hr.continuous
  have hd : 0 ≤ d+γ*K₂ := (abs_nonneg _).trans (hBudget 0 (by decide) (0 : Cell))
  obtain ⟨hs, hcap⟩ := hW r hr hcR (d+γ*K₂) hd
    (hBudget 0 (by decide)) (hBudget 4 le_rfl)
  refine ⟨hcR, fun θ hθ J f => ?_⟩
  exact (abs_matchedSignedAxialPairing_physical_le a c θ₀ θ hc hθ₀ hθ hFloor J r hcR f hs).trans
    (mul_le_mul_of_nonneg_right hcap
      (Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))

theorem opNorm_le_of_ae_gauge_symbol
    (W : CellL2 →L[ℂ] CellL2) (w : Cell → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hw : ∀ x, ‖w x‖ ≤ K)
    (hW : ∀ u, ∀ᵐ x ∂(volume : Measure Cell), W u x = w x * u x) :
    ‖W‖ ≤ K := by
  apply W.opNorm_le_bound hK
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hW u] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hw x) (norm_nonneg _)

/-- The imaginary signed contribution of a bounded potential is
controlled by the weighted physical mass at all matching heights. -/
theorem abs_dividedSignedPotential_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (W : X →L[ℂ] X) (u su : X) (hS : ‖su‖ ≤ ‖u‖) (c θ₀ θ P : ℝ)
    (hc : 0 < c) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hP : c*‖u‖^2 ≤ P) :
    |(inner ℂ su (W u)).im/θ| ≤ (‖W‖/(θ₀*c))*P := by
  have hθpos := hθ₀.trans_le hθ
  have hNorm : ‖inner ℂ su (W u)‖ ≤ ‖W‖*‖u‖^2 := by
    calc
      _ ≤ ‖su‖ * ‖W u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖W‖*‖u‖) :=
        mul_le_mul hS (W.le_opNorm u) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  rw [abs_div,abs_of_pos hθpos]
  calc
    _ ≤ ‖W‖*‖u‖^2/θ :=
      div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans hNorm) hθpos.le
    _ ≤ ‖W‖*‖u‖^2/θ₀ := div_le_div_of_nonneg_left (by positivity) hθ₀ hθ
    _ = (‖W‖/(θ₀*c))*(c*‖u‖^2) := by field_simp [hc.ne',hθ₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)

end PeriodicAcoustic.Class66
