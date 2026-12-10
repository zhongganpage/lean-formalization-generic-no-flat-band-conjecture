import PeriodicAcoustic.Class66FullPerturbation

/-! A prescribed signed-form tolerance follows from a uniform axial
derivative bound, a small profile difference, and a small shear. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class39 Class43 Class60
attribute [local instance] circleHaarMeasureSpace

theorem exists_matchedCoefficient_fullSignedError_tolerance
    (a c θ₀ A ε : ℝ) (hc : 0 < c) (hθ₀ : 0 < θ₀) (hA : 0 ≤ A)
    (hε : 0 < ε) (hFloor : ∀ n : ℤ, c ≤ |axialMomentum a n|) :
    ∃ d₀ > 0, ∃ γ₀ ∈ Ioc 0 1,
      ∀ (α αref : Cell → ℝ) (γ : ℝ), γ ∈ Icc 0 γ₀ → (∀ x, 0 ≤ α x) →
        SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        SmoothPeriodicScalar (fun x => (αref x : ℂ)) →
        AxialDerivativesBounded 4 A α → AxialDerivativesBounded 4 d₀ (α-αref) →
        let r := fun x => matchedAxialCoefficient (α x) γ-αref x
        ∃ hr : Continuous r, ∀ θ ≥ θ₀, ∀ u : formGraph 0,
          |matchedPhysicalSignedAxialForm a θ₀ θ (axialProfileMultiplier r hr) u| ≤
            ε * matchedAxialMomentumMass a u := by
  obtain ⟨K₁,K₂,hK₁,hK₂,hBudget⟩ :=
    exists_matchedCoefficient_signedError_budget a c θ₀ A hc hθ₀ hA hFloor
  let d := ε/(2*(1+K₁))
  let γmax := min 1 (d/(1+K₂))
  have hd : 0 < d := by dsimp only [d]; positivity
  have hγmax : 0 < γmax := lt_min zero_lt_one (by positivity)
  refine ⟨d,hd,γmax,⟨hγmax,min_le_left _ _⟩,?_⟩
  intro α αref γ hγ hα hs hsref hB hDiff
  let r := fun x => matchedAxialCoefficient (α x) γ-αref x
  obtain ⟨hr,hFinite⟩ := hBudget α αref γ d hγ.1 (hγ.2.trans (min_le_left _ _)) hα hs hsref hB hDiff
  have hγd : γ*K₂ ≤ d := by
    have hγ' := (le_div_iff₀ (show 0 < 1+K₂ by positivity)).mp
      (hγ.2.trans (show γmax ≤ d/(1+K₂) from min_le_right _ _))
    nlinarith only [hγ.1,hγ']
  have hdε : 2*d*(1+K₁) = ε := by
    dsimp only [d]
    field_simp [show 1+K₁ ≠ 0 by positivity]
  have hTol : K₁*(d+γ*K₂) ≤ ε := by
    have h := mul_le_mul_of_nonneg_left (add_le_add (le_refl d) hγd) hK₁
    nlinarith only [h,hdε,hd.le]
  refine ⟨hr, fun θ hθ u => ?_⟩
  have hK : 0 ≤ K₁*(d+γ*K₂) := mul_nonneg hK₁ (add_nonneg hd.le (mul_nonneg hγ.1 hK₂))
  have hForm := abs_matchedPhysicalSignedAxialForm_le_of_finite a θ₀ θ _ (hθ₀.trans_le hθ).ne'
    hK (axialProfileMultiplier r hr) (axialProfileMultiplier_isSelfAdjoint r hr) (hFinite θ hθ) u
  exact hForm.trans (mul_le_mul_of_nonneg_right hTol
    (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))

end PeriodicAcoustic.Class66
