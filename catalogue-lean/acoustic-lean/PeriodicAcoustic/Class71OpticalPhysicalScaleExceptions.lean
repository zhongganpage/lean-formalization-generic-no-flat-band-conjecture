import PeriodicAcoustic.Class71OpticalScaleUniform
import PeriodicAcoustic.Class71OpticalScaleExceptions

/-! The physical matched interval has finite exceptional scales when
the low-scale all-energy anchor and analytic fibre lists are available. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem opticalPhysicalFlatScales_finite_of_strict_margin
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (c : TransversePhase) (d₀ d₁ γ K : ℝ) (hd₀ : 0 < d₀) (hD : d₀ < d₁)
    (hγ : 0 < γ) (hK : 0 ≤ K)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b)
    (hGap : d₁*K < 2*Real.pi*Real.sqrt γ)
    {I : Set ℝ} (hI : IsPreconnected I) (hJ : Icc (0:ℝ) 1 ⊆ I) (k₀ : Phase)
    (L : ∀ k : Phase, AnalyticFibreList ((fun d => opticalPhysicalField b ρ₀ G c d γ) ∘
      opticalScaleIntervalParam d₀ d₁) I k)
    (hAnchor : NoFlatOn (opticalPhysicalField b ρ₀ G c d₀ γ) univ) (R : ℝ) (hR : 0 ≤ R)
    (hFinite : ∀ k E, {i | (L k).branch i 0 ≤ E}.Finite)
    (hNonneg : ∀ k i t, t ∈ Icc (0:ℝ) 1 → 0 ≤ (L k).branch i t)
    (hSpeed : ∀ k i t, t ∈ Icc (0:ℝ) 1 →
      |deriv ((L k).branch i) t| ≤ R*(1+(L k).branch i t)) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) (opticalSliceCholesky G hGc hGpos)
      (opticalHorizontalCoefficients_summable D c)
    (∀ y, (C y)^2*ρ₀ (axialCirclePoint 0 y)/(bbar (axialCirclePoint 0 y))^2 ≤ K^2) →
    {d ∈ Icc d₀ d₁ | ∃ E, Flat (opticalPhysicalField b ρ₀ G c d γ) E}.Finite := by
  intro bbar C hBudget
  obtain ⟨E₀,_,hNoFlat⟩ := exists_optical_physical_uniform_highEnergy_of_strict_margin
    b ρ₀ hb hbpos hρs hρpos hρstat G hGc hGsym hGpos hG c d₁ γ K hγ hK hDensity D hGap hBudget
  refine opticalFlatScales_finite_on_interval (fun d => opticalPhysicalField b ρ₀ G c d γ) d₀ d₁ hD
    hI hJ k₀ L hAnchor R E₀ hR hFinite hNonneg hSpeed ?_
  intro d hd E hE
  exact hNoFlat d (hd₀.trans_le hd.1) hd.2 E (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hE)))

end PeriodicAcoustic.Class71
