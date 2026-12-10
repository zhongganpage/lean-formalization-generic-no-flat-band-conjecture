import PeriodicAcoustic.Class66MatchedSignedHeight
import PeriodicAcoustic.Class66MatchedShell

/-! The finite reference shell gap persists at the energy-dependent
height for every real transverse phase in the uniform shell regime. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class60

theorem matchedReferenceSignedFiniteForm_shell_lower (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ θ : ℝ) (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (β : Fin 2 → ℝ) {e L δ : ℝ}
    (he : anisotropicShellCutoff C (stationaryTransverseShifts A) L ≤ e)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ F u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm A a θ₀ F u)
    (F : Finset Index) (hF : ∀ n ∈ F, anisotropicShell C β e L (Fin.tail n)) (u : Index → ℂ) :
    δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤ matchedReferenceSignedFiniteForm A a θ₀ θ F u :=
  matchedReferenceSignedFiniteForm_lower A a θ₀ θ δ hθ₀ hθ F u
    (stationarySignedFiniteForm_shell_lower A C hC hpos a θ₀ β he hline hzero F hF)

theorem exists_uniform_matchedReference_shell_gap (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (a θ₀ L δ : ℝ) (hθ₀ : 0 < θ₀) (hL : 0 ≤ L)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ₀ F u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm A a θ₀ F u) :
    ∃ γ₀ > 0, ∃ e₀ > 0, ∀ γ ∈ Icc 0 γ₀, ∀ e ≥ e₀, ∀ β : Fin 2 → ℝ,
      ∀ (F : Finset Index),
        (∀ n ∈ F, anisotropicShell C β e (L*(1+matchedHeight θ₀ γ e)) (Fin.tail n)) →
        ∀ u : Index → ℂ, δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
          matchedReferenceSignedFiniteForm A a θ₀ (matchedHeight θ₀ γ e) F u := by
  obtain ⟨γ₀,hγ₀,e₀,he₀,hCutoff⟩ :=
    exists_uniform_matchedShellCutoff C (stationaryTransverseShifts A) θ₀ L hL
  refine ⟨γ₀,hγ₀,e₀,he₀,fun γ hγ e he β F hF u => ?_⟩
  exact matchedReferenceSignedFiniteForm_shell_lower A C hC hpos a θ₀ _
    hθ₀ (matchedHeight_ge hθ₀.le hγ.1 (he₀.le.trans he)) β (hCutoff γ hγ e he).le
    hline hzero F hF u

end PeriodicAcoustic.Class66
