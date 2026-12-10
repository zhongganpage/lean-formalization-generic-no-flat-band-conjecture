import PeriodicAcoustic.Class70PrimitiveAnalyticPencil
import PeriodicAcoustic.Class70PhysicalScalarFourier

/-! The actual fixed-energy scalar from the matched primitive cell fits
the same anisotropic widths as its principal correction. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

theorem exists_primitiveGaugeSymbol_anisotropic_norm
    (αreal : Cell → ℝ) (hαPos : ∀ x, 0 < αreal x)
    (Greal : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (α : (Fin 3 → ℂ) → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (w v ρ : Fin 3 → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (hρv : ∀ i, ρ i < v i) (hvw : ∀ i, v i < w i)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hα₀ : ∀ z ∈ coordinateStrip w, α z ≠ 0)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) {z : ℂ | |z.im| < w 0})
    (hGP : ∀ z : ℂ, |z.im| < w 0 → ∀ n : ℤ, G (z+(n : ℂ)) = G z)
    (hGR : ∀ (t : ℝ) i j, G t i j = (Greal t i j : ℂ))
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : ℝ,
      let V := primitiveGaugeSymbol N αreal Greal E
      Continuous V ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff V n‖) := by
  obtain ⟨N₀,hAnalytic⟩ := exists_primitiveGaugeSymbol_analytic_bound
    αreal hαPos Greal α G w v ρ hρ hρv hvw hα hα₀ hαP hαR hG hGP hGR
  obtain ⟨K,_,hWeighted⟩ := exists_physicalScalar_anisotropicNorm_bound v ρ η₀ η δ hδ hρ hρv hη₀ hη
  refine ⟨N₀,fun N hN E => ?_⟩
  let S := zeroFreeGaugeAnalyticSymbol (complexPrimitiveMatchingFactor N α)
    (complexPrimitiveNormalizedField N α G) E
  obtain ⟨hS,hSP,hSR,M,hM,hCap⟩ := hAnalytic N hN E
  exact ⟨(hWeighted S _ M hM.le hS hSP hSR hCap).1,(hWeighted S _ M hM.le hS hSP hSR hCap).2.1⟩

end PeriodicAcoustic.Class70
