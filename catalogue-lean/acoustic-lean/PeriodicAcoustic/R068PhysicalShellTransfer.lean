import PeriodicAcoustic.R068PhysicalPacketBound
import PeriodicAcoustic.R068AngularShellTransfer
import PeriodicAcoustic.R068PencilExponent

/-! A uniform nearby-label calibration determines the classical exponent on
the whole angular shell, using physical wave packets in the actual domains. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal Manifold ContDiff BigOperators

namespace PeriodicAcoustic.Remark068

/-- Local data of a smooth second-order operator family in one chart at a
specified shell point. The symbol is the frozen second-order coordinate row. -/
structure AngularPhaseChart {M J I K : Type*} [Fintype I] [Fintype K]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] (μ : Measure M)
    (P : J → (Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)) (symbol : J → ℝ) where
  chart : OpenPartialHomeomorph M LocalPlane
  smoothChart : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, LocalPlane) ∞ chart chart.source
  coordinateMeasure : Measure LocalPlane
  coordinateHaar : coordinateMeasure.IsAddHaarMeasure
  density : LocalPlane → ℝ≥0
  smoothDensity : ContDiff ℝ ∞ (fun x => (density x : ℝ))
  measurableDensity : Measurable density
  positiveDensity : ∀ x, 0 < (density x : ℝ)
  chartDensity :
    Measure.map chart.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
      (Measure.comap Subtype.val coordinateMeasure : Measure chart.target).withDensity
        (fun x : chart.target => (density x : ℝ≥0∞))
  center : LocalPlane
  covector : LocalPlane →L[ℝ] ℝ
  radius : ℝ
  positiveRadius : 0 < radius
  insideChart : Metric.closedBall center radius ⊆ chart.target
  smoothAction : J → SmoothChartL2Test M μ → Lp ℂ 2 μ
  closedExtension : ∀ j, closure (range fun f : SmoothChartL2Test M μ =>
    (f.toLp, smoothAction j f)) ⊆ (P j).graph
  differential : J → (M → ℂ) → M → ℂ
  coordinateDifferential : J → (LocalPlane → ℂ) → LocalPlane → ℂ
  physicalAction : ∀ j (f : SmoothChartL2Test M μ),
    (smoothAction j f : M → ℂ) =ᵐ[μ] differential j f.value
  coordinateAction : ∀ j (f : M → ℂ) (g : LocalPlane → ℂ),
    EqOn f (fun x => g (chart x)) chart.source →
      ∀ x ∈ chart.source, differential j f x = coordinateDifferential j g (chart x)
  physicalLocal : ∀ j (f : M → ℂ) (x : M),
    (f =ᶠ[𝓝 x] fun _ => 0) → differential j f x = 0
  coordinateLocal : ∀ j (g : LocalPlane → ℂ) (x : LocalPlane),
    (g =ᶠ[𝓝 x] fun _ => 0) → coordinateDifferential j g x = 0
  rows : J → PlanarPacketPencil I K
  coordinateRows : ∀ j (h : ℝ) (f : LocalPlane → ℂ), ContDiff ℝ ∞ f →
    (fun y => halfDensityCoordinateOperator density
      (fun g z => ((h ^ 2 : ℝ) : ℂ) * coordinateDifferential j g z) f y) = (rows j).eval h f
  principalSymbol : ∀ j, (rows j).frozenSymbol center covector = (symbol j : ℂ)

/-- On the whole classical shell, the local operator coefficients give
simultaneous packet estimates without assuming any spectral approximation. -/
theorem AngularPhaseChart.packet_estimates
    {M J I K : Type*} [Fintype J] [Fintype I] [Fintype K]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] {μ : Measure M}
    {P : J → (Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)} {symbol : J → ℝ}
    (A : AngularPhaseChart (I := I) (K := K) μ P symbol) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (u : Lp ℂ 2 μ) (Pu : J → Lp ℂ 2 μ),
        ‖u‖ = 1 ∧ (∀ j, (u, Pu j) ∈ (P j).graph) ∧
        (∑ j, ‖((((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • Pu j - (symbol j : ℂ) • u‖ ^ 2) ≤
          C / (n : ℝ) := by
  let _ : A.coordinateMeasure.IsAddHaarMeasure := A.coordinateHaar
  obtain ⟨C, hC, hBound⟩ := exists_angular_packets_with_physical_residual_bound
    A.chart A.smoothChart μ A.coordinateMeasure A.density A.smoothDensity A.measurableDensity
    A.positiveDensity A.chartDensity A.center A.covector A.positiveRadius A.insideChart P
    A.smoothAction A.closedExtension A.differential A.coordinateDifferential A.physicalAction
    A.coordinateAction A.physicalLocal A.coordinateLocal A.rows symbol A.coordinateRows A.principalSymbol
  exact ⟨C, hC, (eventually_gt_atTop (0 : ℕ)).mono fun n hn => hBound n hn⟩

/-- Uniform calibration of nearby physical joint eigenlabels forces a single
Floquet exponent on the full classical shell of a finite waveform pencil. -/
theorem common_finiteWaveform_exponent_of_physical_angular_charts
    {M J I K ι X : Type*} [Fintype J] [Fintype I] [Fintype K]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] (μ : Measure M)
    (P : J → (Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)) (hP : ∀ j, IsSelfAdjoint (P j))
    (B : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (eigenvalue : ι → J → ℝ) (hEigen : ∀ i j,
      (B i, (eigenvalue i j : ℂ) • B i) ∈ (P j).graph)
    (j₀ : J) (s : X → J → ℝ) (hs : ∀ x, s x j₀ = 1)
    (chart : ∀ x, AngularPhaseChart (I := I) (K := K) μ P (s x))
    {σ : ℝ} (hσ : 0 < σ) (base : ℝ → ℝ) (coeff : J → ℝ → ℝ)
    (hb : Continuous base) (hbp : Function.Periodic base 1)
    (hc : ∀ j, Continuous (coeff j)) (hcp : ∀ j, Function.Periodic (coeff j) 1)
    (r : (J → ℝ) → ℝ → ℝ)
    (hr : ∀ w, (∀ t, 0 < finiteWaveform base coeff w t) →
      PositivePeriodicRiccati σ (finiteWaveform base coeff w) (r w))
    (hpos : ∀ x t, 0 < finiteWaveform base coeff (s x) t)
    (δ ν : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hδ : Tendsto δ atTop (𝓝 0))
    (hCal : ∀ᶠ n : ℕ in atTop, ∀ i,
      |((n : ℝ) ^ 2)⁻¹ * eigenvalue i j₀ - 1| ≤ fourthRootScale n →
      |riccatiExponent (r (fun j => ((n : ℝ) ^ 2)⁻¹ * eigenvalue i j)) - ν n| ≤
        C * |((n : ℝ) ^ 2)⁻¹ * eigenvalue i j₀ - 1| + δ n) :
    ∀ x y, riccatiExponent (r (s x)) = riccatiExponent (r (s y)) :=
  common_shell_exponent_of_closed_angular_packets B P hP eigenvalue hEigen j₀ s hs
    (fun x => (chart x).packet_estimates) (fun w => riccatiExponent (r w))
    (fun x => continuousAt_finiteWaveform_exponent hσ base coeff hb hbp hc hcp r hr (s x) (hpos x))
    δ ν C hC hδ hCal

end PeriodicAcoustic.Remark068
