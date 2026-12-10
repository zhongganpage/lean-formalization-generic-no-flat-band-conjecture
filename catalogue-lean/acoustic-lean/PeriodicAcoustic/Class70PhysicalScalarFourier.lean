import PeriodicAcoustic.Class70StripWeightedNorm
import PeriodicAcoustic.Class70GaugeRealRestriction

/-! A bounded periodic analytic scalar gives the required weighted norm
of its actual real-torus multiplication coefficient. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21

attribute [local instance] circleHaarMeasureSpace

theorem exists_physicalScalar_anisotropicNorm_bound
    (w ρ : Fin 3 → ℝ) (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ i, 0 ≤ ρ i) (hWidth : ∀ i, ρ i < w i)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ K ≥ 0, ∀ (S : (Fin 3 → ℂ) → ℂ) (V : Cell → ℂ) (M : ℝ), 0 ≤ M →
      AnalyticOnNhd ℂ S (coordinateStrip w) →
      (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → S (z+(fun i => (n i : ℂ))) = S z) →
      (∀ x : Phase, S (complexPhasePoint x) = V (torusProjection x)) →
      (∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) → ‖S z‖ ≤ M) →
      Continuous V ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff V n‖) ∧
        anisotropicAnalyticNorm η₀ η (mFourierCoeff V) ≤ M*K := by
  obtain ⟨K,hK,hNorm⟩ := exists_anisotropicAnalyticNorm_le_of_coordinateStrip w ρ η₀ η δ hδ hρ
    hWidth hη₀ hη
  refine ⟨K,hK,fun S V M hM hS hSP hSR hCap => ?_⟩
  have hC : Continuous (complexPhasePoint : Phase → Fin 3 → ℂ) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hMaps : MapsTo complexPhasePoint (univ : Set Phase) (coordinateStrip w) := by
    intro t _ j
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using (hρ j).trans_lt (hWidth j)
  have hSC : Continuous (S ∘ complexPhasePoint) :=
    continuousOn_univ.mp (hS.continuousOn.comp hC.continuousOn hMaps)
  have hSR' : S ∘ complexPhasePoint = V ∘ torusProjection := funext hSR
  have hV := torusProjection_quotient.continuous_iff.mpr (hSR' ▸ hSC)
  have hP (i : Fin 3) (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip w) :
      S (z+Pi.single i 1) = S z := by
    let n : Fin 3 → ℤ := Pi.single i 1
    have hn : (fun j => (n j : ℂ)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [n,hj]
    rw [← hn]
    exact hSP z n hz
  refine ⟨hV,hNorm V hV S M hM (fun x => ?_) hS hP hCap⟩
  have hx : stripHeightLift 0 x = complexPhasePoint x := by
    funext j
    simp only [stripHeightLift,complexPhasePoint,Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero]
  rw [hx,hSR]

end PeriodicAcoustic.Class70
