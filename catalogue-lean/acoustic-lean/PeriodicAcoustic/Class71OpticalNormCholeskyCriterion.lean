import PeriodicAcoustic.Class71OpticalNormCriterion

/-! The transverse metric supplies its optical factor directly, so the
pointwise criterion requires no separately supplied factorization. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem opticalTransverseProfile_stationary
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (i j : Fin 2) : AxiallyStationary (opticalTransverseProfile G hG i j) := by
  intro x t
  have h : transversePoint (x+coordinateShift 0 t) = transversePoint x := by
    funext k
    simp [transversePoint,coordinateShift]
  exact congrArg (fun y => G y i j) h

def opticalStationaryCholesky (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j)) :
    Fin 2 → Fin 2 → C(Cell,ℝ) :=
  opticalHorizontalCholesky (opticalTransverseProfile G hGc) (fun x z hz => hGpos (transversePoint x) z hz)

theorem opticalStationaryCholesky_factor (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (j k : Fin 2) :
    opticalTransverseProfile G hGc j k =
      ∑ i, opticalStationaryCholesky G hGc hGpos i j * opticalStationaryCholesky G hGc hGpos i k := by
  have hs (i j : Fin 2) : opticalTransverseProfile G hGc i j = opticalTransverseProfile G hGc j i := by
    ext x
    exact hGsym (transversePoint x) i j
  exact opticalHorizontalCholesky_factor _ hs _ j k

def opticalSliceCholesky (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (y : TransverseCell) (i j : Fin 2) : ℝ :=
  opticalStationaryCholesky G hGc hGpos i j (axialCirclePoint 0 y)

theorem opticalStationaryCholesky_lift
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (x : Cell) (i j : Fin 2) :
    opticalStationaryCholesky G hGc hGpos i j x = opticalSliceCholesky G hGc hGpos (transversePoint x) i j := by
  let y := transversePoint x
  let x₀ := axialCirclePoint 0 y
  have h : transversePoint x₀ = y := rfl
  change opticalStationaryCholesky G hGc hGpos i j x = opticalStationaryCholesky G hGc hGpos i j x₀
  fin_cases i <;> fin_cases j
  · change Real.sqrt (G y 0 0) = Real.sqrt (G (transversePoint x₀) 0 0)
    rw [h]
  · change G y 0 1 / Real.sqrt (G y 0 0) =
      G (transversePoint x₀) 0 1 / Real.sqrt (G (transversePoint x₀) 0 0)
    rw [h]
  · rfl
  · change Real.sqrt (G y 1 1 - (G y 0 1 / Real.sqrt (G y 0 0))*(G y 0 1 / Real.sqrt (G y 0 0))) =
      Real.sqrt (G (transversePoint x₀) 1 1 - (G (transversePoint x₀) 0 1 /
        Real.sqrt (G (transversePoint x₀) 0 0))*(G (transversePoint x₀) 0 1 /
        Real.sqrt (G (transversePoint x₀) 0 0)))
    rw [h]

set_option maxHeartbeats 1000000 in
theorem exists_optical_physical_highEnergy_of_strict_margin
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (c : TransversePhase) (d γ K : ℝ) (hd : 0 < d) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b)
    (hGap : d*K < 2*Real.pi*Real.sqrt γ) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let B (y : TransverseCell) := bbar (axialCirclePoint 0 y)
    let R (y : TransverseCell) := ρ₀ (axialCirclePoint 0 y)
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) (opticalSliceCholesky G hGc hGpos)
      (opticalHorizontalCoefficients_summable D c)
    (∀ y, (C y)^2*R y/(B y)^2 ≤ K^2) →
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ NoFlatOn (opticalPhysicalField b ρ₀ G c d γ) (Ici E₀) := by
  intro bbar B R C hBudget
  exact exists_optical_physical_highEnergy_of_pointwise_norm b ρ₀ hb hbpos hρs hρpos hρstat
    G hGc hGsym hGpos hG (opticalTransverseProfile_stationary G hGc)
    (opticalStationaryCholesky G hGc hGpos) (opticalSliceCholesky G hGc hGpos)
    (opticalStationaryCholesky_lift G hGc hGpos) (opticalStationaryCholesky_factor G hGc hGsym hGpos)
    c d γ K hd hγ hK hDensity D hGap hBudget

end PeriodicAcoustic.Class71

