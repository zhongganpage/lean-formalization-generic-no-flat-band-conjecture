import PeriodicAcoustic.Class70StretchedComplexField
import PeriodicAcoustic.Class70LayeredShearBudget
import PeriodicAcoustic.Class70StretchedScalarFourier

/-! Supply the exact physical Step 1 potential to the stretched
comparison using analytic data for the original layered tensor. -/

noncomputable section

open UnitAddTorus Set Matrix MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

theorem continuous_and_summable_matchedStretchedLayeredPhysicalSymbol
    (αreal : Cell → ℝ) (areal : UnitAddCircle → ℝ)
    (vreal : UnitAddCircle → Fin 2 → ℝ) (greal : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (ψreal : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (Rreal : Field) (d ν E : ℝ)
    (ha : ∀ t, areal t ≠ 0) (hαRealPos : ∀ x, 0 < αreal x)
    (hSlope : ∀ (j : Fin 2) (y : Cell), realCoordinateDeriv 0 (fun z : Cell => ψreal j (z 0)) y =
      c j-vreal (y 0) j/areal (y 0))
    (α : (Fin 3 → ℂ) → ℂ) (A : ℂ → ℂ) (V : Fin 2 → ℂ → ℂ) (G : ℂ → Fin 2 → Fin 2 → ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (w u ρ : Fin 3 → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (hρu : ∀ i, ρ i < u i) (h₀ : u 0 ≤ w 0)
    (hMap : MapsTo (inverseStretchedShear ψ d) (coordinateStrip u) (coordinateStrip w))
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) {z | |z.im| < u 0})
    (hψP : ∀ i t, |t.im| < u 0 → ∀ n : ℤ, ψ i (t+(n : ℂ)) = ψ i t)
    (hψR : ∀ i (t : ℝ), ψ i t = (ψreal i t : ℂ))
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hαPos : ∀ z ∈ coordinateStrip w, 0 < (α z).re) (hν : 0 ≤ ν)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hA : AnalyticOnNhd ℂ A (opticalStrip (w 0)))
    (hA₀ : ∀ z ∈ opticalStrip (w 0), A z ≠ 0)
    (hAP : ∀ z ∈ opticalStrip (w 0), ∀ n : ℤ, A (z+(n : ℂ)) = A z)
    (hAR : ∀ t : ℝ, A t = (areal t : ℂ))
    (hV : ∀ j, AnalyticOnNhd ℂ (V j) (opticalStrip (w 0)))
    (hVP : ∀ j z, z ∈ opticalStrip (w 0) → ∀ n : ℤ, V j (z+(n : ℂ)) = V j z)
    (hVR : ∀ j (t : ℝ), V j t = (vreal t j : ℂ))
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (opticalStrip (w 0)))
    (hGP : ∀ z ∈ opticalStrip (w 0), ∀ n : ℤ, G (z+(n : ℂ)) = G z)
    (hGR : ∀ (t : ℝ) i j, G t i j = (greal t i j : ℂ))
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun z => R z i j) (coordinateStrip w))
    (hRP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → R (z+(fun i => (n i : ℂ))) = R z)
    (hRR : ∀ x : Phase, ∀ i j, R (complexPhasePoint x) i j = (Rreal (torusProjection x) i j : ℂ))
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    let F := stretchedLayeredMatchedField αreal areal vreal greal d ν Rreal
    let T := stretchedLayeredPhysicalSymbol αreal ψreal d ν F E
    Continuous T ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff T n‖) := by
  let J := complexLayeredShearJacobian A V c
  let B := complexNormalizedLayeredReference A V G c
  let U := normalizedStretchedPerturbation α J R ψ d ν
  let B' := complexStretchedNormalizedField d B U
  have hTo (z : ℂ) (hz : |z.im| < u 0) : z ∈ opticalStrip (w 0) := abs_lt.mp (hz.trans_le h₀)
  have hB (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => B z i j) (coordinateStrip u) :=
    analyticOnNhd_complexNormalizedLayeredReference A V G c u (hA.mono hTo)
      (fun z hz => hA₀ z (hTo z hz)) (fun k => (hV k).mono hTo) (fun k l => (hG k l).mono hTo) i j
  have hBP := complexNormalizedLayeredReference_lattice_add A V G c u
    (fun z hz => hAP z (hTo z hz)) (fun k z hz => hVP k z (hTo z hz)) (fun z hz => hGP z (hTo z hz))
  have hBR := complexNormalizedLayeredReference_agrees_real A V G areal vreal greal c hAR hVR hGR
  have hU (i j : Fin 3) : AnalyticOnNhd ℂ (fun z => U z i j) (coordinateStrip u) :=
    analyticOnNhd_normalizedStretchedPerturbation_entry α J R ψ d ν u w hMap hψ hα hαPos hν
      (analyticOnNhd_complexLayeredShearJacobian A V c w hA hA₀ hV) hR i j
  have hUP := normalizedStretchedPerturbation_lattice_add α J R ψ d ν u w hψP hMap hαP
    (fun z n hz => complexLayeredShearJacobian_lattice_add A V c w hAP hVP z n hz) hRP
  have hUR := normalizedStretchedPerturbation_agrees_real α J R ψ αreal areal vreal ψreal c d ν Rreal
    hψR hαR (complexLayeredShearJacobian_agrees_real A V c areal vreal hAR hVR) hRR
  have hB'P (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip u) :
      B' (z+(fun k => (n k : ℂ))) = B' z := by
    have hBe : B (z+(fun k => (n k : ℂ))) = B z := hBP z n hz
    have hUe : U (z+(fun k => (n k : ℂ))) = U z := hUP z n hz
    funext i j
    simp only [B',complexStretchedNormalizedField,hBe,hUe]
  exact continuous_and_summable_stretchedLayeredPhysicalSymbol αreal ψreal d ν _ E
    α ψ B' w u ρ hρ hρu hMap hψ hψP hψR hα hαPos hν hαP hαR
    (analyticOnNhd_complexStretchedNormalizedField d B U u hB hU) hB'P
    (complexStretchedNormalizedField_agrees_real d ν B U αreal areal vreal greal ψreal c Rreal
      ha (fun x => (add_pos_of_pos_of_nonneg (hαRealPos x) hν).ne') hSlope hBR hUR)
    η₀ η δ hδ hη₀ hη

theorem noFlatOn_stretchedLayered_of_normalizedOmissions
    (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ) (d ν : ℝ) (A : Field)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hPos : ∀ x, 0 < α x) (hν : 0 ≤ ν)
    (hψ : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle)))
    (hSym : ∀ x i j, stretchedLayeredNormalizedField α ψ d ν A x i j =
      stretchedLayeredNormalizedField α ψ d ν A x j i)
    (hSmooth : ∀ i j, SmoothPeriodicScalar (fun x => (stretchedLayeredNormalizedField α ψ d ν A x i j : ℂ)))
    (I : Set ℝ)
    (hOmit : ∀ E ∈ I, ∀ W : CellL2 →L[ℂ] CellL2,
      (∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x = stretchedLayeredPhysicalSymbol α ψ d ν A E x*v x) →
      ∃ k, ¬ PresentWithPotential (stretchedLayeredNormalizedField α ψ d ν A) W k 0) :
    NoFlatOn A I := by
  intro E hE
  obtain ⟨W,hGauge,hSymbol⟩ := exists_stretchedLayered_present_iff_normalized_potential α ψ d ν A
    hα hPos hν hψ hSym hSmooth E
  obtain ⟨k,hk⟩ := hOmit E hE W hSymbol
  exact ⟨k,fun hp => hk ((hGauge k).mp hp)⟩

end PeriodicAcoustic.Class70
