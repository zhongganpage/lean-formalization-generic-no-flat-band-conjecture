import PeriodicAcoustic.Class70OpticalPrincipalReal

/-! The weighted Fourier smallness estimate for the actual physical
principal perturbation of the independent-profile tensor. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

private theorem continuous_analytic_realRestriction
    (F : (Fin 3 → ℂ) → ℂ) (g : Cell → ℂ) (w : Fin 3 → ℝ)
    (hw : ∀ k, 0 < w k) (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hReal : ∀ t : Phase, F (complexPhasePoint t) = g (torusProjection t)) :
    Continuous g := by
  have hC : Continuous (complexPhasePoint : Phase → Fin 3 → ℂ) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hMaps : MapsTo complexPhasePoint (univ : Set Phase) (coordinateStrip w) := by
    intro t _ j
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using hw j
  have hFE : Continuous (F ∘ complexPhasePoint) :=
    continuousOn_univ.mp (hF.continuousOn.comp hC.continuousOn hMaps)
  have he : F ∘ complexPhasePoint = g ∘ torusProjection := funext hReal
  exact torusProjection_quotient.continuous_iff.mpr (he ▸ hFE)

theorem exists_normalizedAngularPrincipalError_anisotropic_bound
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) {A : Fin 2 → ℂ → ℂ} {a b : Fin 2 → ℝ}
    (E : ∀ j, ComplexOpticalChart (C j) (A j) (a j) (b j))
    (hA : ∀ j, AnalyticOnNhd ℂ (A j) (opticalStrip (a j)))
    (hAP : ∀ j z, z ∈ opticalStrip (a j) → ∀ n : ℤ, A j (z+(n : ℂ)) = A j z)
    (hAR : ∀ j (t : ℝ), A j t = (J j t : ℂ))
    (α : (Fin 3 → ℂ) → ℂ) (αreal : Cell → ℝ) (m r : ℝ) (hm : 0 < m)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip (angularStripWidths r a)))
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
      α (z+(fun j => (n j : ℂ))) = α z)
    (hαPos : ∀ z ∈ coordinateStrip (angularStripWidths r a), m ≤ (α z).re)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (ρ : Fin 3 → ℝ) (w₀ : ℝ) (γ : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hρ : ∀ j, 0 ≤ ρ j) (hWidth : ∀ j, ρ j < angularStripWidths r b j)
    (hw₀ : w₀+δ ≤ (2*Real.pi)*ρ 0) (hγ : ∀ j, γ j+δ ≤ (2*Real.pi)*ρ j.succ) :
    ∃ K ≥ 0, ∀ (Rreal : Field) (R : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (ε : ℝ), 0 ≤ ε →
      (∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip (angularStripWidths r a))) →
      (∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip (angularStripWidths r a) →
        R (z+(fun j => (n j : ℂ))) = R z) →
      (∀ z ∈ coordinateStrip (angularStripWidths r a), ∀ i j, ‖R z i j‖ ≤ ε) →
      (∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ)) →
      ∀ i j : Fin 3,
        let c := mFourierCoeff (fun x => (normalizedAngularPrincipalError D αreal Rreal x i j : ℂ))
        Summable (fun n => anisotropicAnalyticWeight w₀ γ n*‖c n‖) ∧
          anisotropicAnalyticNorm w₀ γ c ≤ K*ε := by
  let G (j : Fin 2) := (E j).inverse
  have hG (j : Fin 2) := (E j).inverse_analyticOnNhd
  have hMaps (j : Fin 2) := (E j).inverse_into
  have hGP (j : Fin 2) := (E j).inverse_add_int
  have hα₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip (angularStripWidths r a)) : α z ≠ 0 := by
    intro he
    have hp := hm.trans_le (hαPos z hz)
    simp only [he,Complex.zero_re,lt_self_iff_false] at hp
  obtain ⟨K,hK,hOp⟩ := exists_opticalPrincipalError_anisotropic_bound A G r a b
    hA hG hMaps hAP hGP α m hm hα hαP hαPos ρ w₀ γ δ hδ hρ hWidth hw₀ hγ
  refine ⟨K,hK,fun Rreal R ε hε hR hRP hRcap hRR i j => ?_⟩
  let F (z : Fin 3 → ℂ) := independentOpticalPrincipalError α R A G z i j
  let g (x : Cell) := (normalizedAngularPrincipalError D αreal Rreal x i j : ℂ)
  have hF : AnalyticOnNhd ℂ F (coordinateStrip (angularStripWidths r b)) :=
    analyticOnNhd_independentOpticalPrincipalError A G r a b hA hG hMaps α R hα hα₀ hR i j
  have hReal (t : Phase) : F (complexPhasePoint t) = g (torusProjection t) :=
    independentOpticalPrincipalError_agrees_real D E hAR α R αreal Rreal hαR hRR t i j
  have hg := continuous_analytic_realRestriction F g (angularStripWidths r b)
    (fun j => (hρ j).trans_lt (hWidth j)) hF hReal
  exact hOp R ε hε hR hRP hRcap i j g hg (fun t => by
    have ht : stripHeightLift 0 t = complexPhasePoint t := by
      funext k
      simp only [stripHeightLift,complexPhasePoint,Pi.zero_apply,Complex.ofReal_zero,zero_mul,add_zero]
    rw [ht]
    exact hReal t)

end PeriodicAcoustic.Class70

