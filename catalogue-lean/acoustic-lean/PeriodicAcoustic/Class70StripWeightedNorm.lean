import PeriodicAcoustic.Class70StripPhysicalFourier
import PeriodicAcoustic.Class21CoefficientDecay

/-! A fixed analytic width surplus turns the strip supremum bound into
the weighted Fourier norm used by the stretched comparison. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

/-- The norm constant depends only on the chosen widths, so an order-d
supremum bound gives an order-d analytic Fourier norm on narrower widths. -/
theorem exists_anisotropicAnalyticNorm_le_of_coordinateStrip
    (w ρ : Fin 3 → ℝ) (α : ℝ) (γ : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ j, 0 ≤ ρ j) (hWidth : ∀ j, ρ j < w j)
    (hα : α+δ ≤ (2*Real.pi)*ρ 0)
    (hγ : ∀ j, γ j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ K ≥ 0, ∀ (g : Cell → ℂ), Continuous g → ∀ (f : (Fin 3 → ℂ) → ℂ) (M : ℝ), 0 ≤ M →
      (∀ t : Phase, f (stripHeightLift 0 t) = g (torusProjection t)) →
      AnalyticOnNhd ℂ f (coordinateStrip w) →
      (∀ i z, z ∈ coordinateStrip w → f (z+Pi.single i 1) = f z) →
      (∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖f z‖ ≤ M) →
      Summable (fun n => anisotropicAnalyticWeight α γ n*‖mFourierCoeff g n‖) ∧
      anisotropicAnalyticNorm α γ (mFourierCoeff g) ≤ M*K := by
  let α₀ := (2*Real.pi)*ρ 0
  let γ₀ (j : Fin 2) := (2*Real.pi)*ρ j.succ
  let a (n : Index) := Real.exp (-(α₀*axialLength n+transverseWeight γ₀ n))
  let k (n : Index) := anisotropicAnalyticWeight α γ n*a n
  have ha (n : Index) : 0 ≤ a n := Real.exp_nonneg _
  have haNorm (n : Index) : ‖a n‖ = a n := Real.norm_of_nonneg (ha n)
  have hka (n : Index) : 0 ≤ k n := mul_nonneg (anisotropicAnalyticWeight_nonneg _ _ _) (ha n)
  have hk : Summable k := by
    have h := summable_analyticWeight_of_expDecay a 1 α α₀ δ γ γ₀ zero_le_one hδ hα hγ
      (fun n => by rw [haNorm,one_mul])
    simpa only [haNorm,k] using h
  refine ⟨∑' n, k n,tsum_nonneg hka,fun g hg f M hM hReal hf hPer hCap => ?_⟩
  have hBound (n : Index) : ‖mFourierCoeff g n‖ ≤ M*a n := by
    have h := norm_mFourierCoeff_le_of_coordinateStrip g hg f hReal w ρ M hρ hWidth hf hPer hCap n
    simpa only [a,α₀,γ₀,Fin.sum_univ_succ,axialLength,transverseWeight] using h
  have hSum := summable_analyticWeight_of_expDecay (mFourierCoeff g) M α α₀ δ γ γ₀ hM hδ hα hγ hBound
  refine ⟨hSum,?_⟩
  unfold anisotropicAnalyticNorm
  rw [← tsum_mul_left]
  apply hSum.tsum_le_tsum _ (hk.mul_left M)
  intro n
  exact (mul_le_mul_of_nonneg_left (hBound n) (anisotropicAnalyticWeight_nonneg α γ n)).trans_eq
    (by dsimp only [k]; ring)

end PeriodicAcoustic.Class70
