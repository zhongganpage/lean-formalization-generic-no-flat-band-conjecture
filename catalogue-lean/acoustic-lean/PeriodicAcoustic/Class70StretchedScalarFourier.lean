import PeriodicAcoustic.Class70StretchedPrincipalReal
import PeriodicAcoustic.Class70PhysicalScalarFourier
import PeriodicAcoustic.Class70ZeroFreeGauge

/-! The differentiated scalar factor in the stretched weak pencil
has a finite analytic Fourier norm at every fixed spectral energy. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

open Class21
attribute [local instance] circleHaarMeasureSpace

def stretchedLayeredPhysicalSymbol
    (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ) (d ν : ℝ)
    (A : Field) (E : ℝ) (x : Cell) : ℂ :=
  let B := stretchedLayeredNormalizedField α ψ d ν A
  let f := fun y => Real.sqrt (stretchedLayeredScalar α ψ d ν y)
  (-(E : ℂ))/(f x : ℂ)^2 -
    (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ)

theorem continuous_and_summable_stretchedLayeredPhysicalSymbol
    (αreal : Cell → ℝ) (ψreal : Fin 2 → UnitAddCircle → ℝ) (d ν : ℝ) (A : Field) (E : ℝ)
    (α : (Fin 3 → ℂ) → ℂ) (ψ : Fin 2 → ℂ → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (w u ρ : Fin 3 → ℝ) (hρ : ∀ i, 0 ≤ ρ i) (hρu : ∀ i, ρ i < u i)
    (hMap : MapsTo (inverseStretchedShear ψ d) (coordinateStrip u) (coordinateStrip w))
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) {z | |z.im| < u 0})
    (hψP : ∀ i t, |t.im| < u 0 → ∀ n : ℤ, ψ i (t+(n : ℂ)) = ψ i t)
    (hψR : ∀ i (t : ℝ), ψ i t = (ψreal i t : ℂ))
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hαPos : ∀ z ∈ coordinateStrip w, 0 < (α z).re) (hν : 0 ≤ ν)
    (hαP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w → α (z+(fun i => (n i : ℂ))) = α z)
    (hαR : ∀ x : Phase, α (complexPhasePoint x) = (αreal (torusProjection x) : ℂ))
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun z => B z i j) (coordinateStrip u))
    (hBP : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip u → B (z+(fun i => (n i : ℂ))) = B z)
    (hBR : ∀ x : Phase, ∀ i j, B (complexPhasePoint x) i j =
      (stretchedLayeredNormalizedField αreal ψreal d ν A (torusProjection x) i j : ℂ))
    (η₀ : ℝ) (η : Fin 2 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hη₀ : η₀+δ ≤ (2*Real.pi)*ρ 0) (hη : ∀ j, η j+δ ≤ (2*Real.pi)*ρ j.succ) :
    let V := stretchedLayeredPhysicalSymbol αreal ψreal d ν A E
    Continuous V ∧ Summable (fun n => anisotropicAnalyticWeight η₀ η n*‖mFourierCoeff V n‖) := by
  let q (z : Fin 3 → ℂ) := α (inverseStretchedShear ψ d z)+(ν : ℂ)
  let f (x : Cell) := Real.sqrt (stretchedLayeredScalar αreal ψreal d ν x)
  let S := zeroFreeGaugeAnalyticSymbol q B E
  have hq : AnalyticOnNhd ℂ q (coordinateStrip u) := by
    intro z hz
    exact ((hα _ (hMap hz)).comp (analyticOnNhd_inverseStretchedShear ψ d u hψ z hz)).add analyticAt_const
  have hqP (z : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hz : z ∈ coordinateStrip u) :
      q (z+(fun i => (n i : ℂ))) = q z := by
    simp only [q,inverseStretchedShear_lattice_add ψ d u hψP z n hz,hαP _ n (hMap hz)]
  have hqPos (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip u) : 0 < (q z).re := by
    simp only [q,Complex.add_re,Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg (hαPos _ (hMap hz)) hν
  have hq₀ (z : Fin 3 → ℂ) (hz : z ∈ coordinateStrip u) : q z ≠ 0 := by
    intro he
    have hp := hqPos z hz
    rw [he,Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  have hU (x : Phase) : complexPhasePoint x ∈ coordinateStrip u := by
    intro i
    simpa only [complexPhasePoint,Complex.ofReal_im,abs_zero] using (hρ i).trans_lt (hρu i)
  have hReal (x : Phase) :
      q (complexPhasePoint x) = (stretchedLayeredScalar αreal ψreal d ν (torusProjection x) : ℂ) := by
    change α (inverseStretchedShear ψ d (complexPhasePoint x))+(ν : ℂ) = _
    rw [inverseStretchedShear_agrees_real ψ ψreal hψR d x,hαR,displacementLift_descends]
    rw [stretchedLayeredScalar,Complex.ofReal_add]
  have hFreal (x : Phase) : analyticHalfDensity q (complexPhasePoint x) = (f (torusProjection x) : ℂ) := by
    have hp := hqPos _ (hU x)
    rw [hReal,Complex.ofReal_re] at hp
    rw [analyticHalfDensity,hReal]
    simp only [f,Real.sqrt_eq_rpow,Complex.ofReal_cpow hp.le,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
  let V := stretchedLayeredPhysicalSymbol αreal ψreal d ν A E
  have hSR (x : Phase) : S (complexPhasePoint x) = V (torusProjection x) := by
    exact (zeroFreeGaugeAnalyticSymbol_eq_stretchedGaugeAnalyticSymbol q B E _
      (isOpen_coordinateStrip u) hq hqPos hB _ (hU x)).trans
      (stretchedGaugeAnalyticSymbol_eq_physical_at_real q B f
        (stretchedLayeredNormalizedField αreal ψreal d ν A) E
        _ hU hq hqPos hB hFreal hBR x)
  have hS := analyticOnNhd_zeroFreeGaugeAnalyticSymbol q B E _ hq hq₀ hB
  have hSP := zeroFreeGaugeAnalyticSymbol_lattice_add q B E u hq hq₀ hB hqP hBP
  obtain ⟨M,hM,hCap⟩ := exists_norm_le_closed_coordinateStrip S u ρ hρu hS.continuousOn hSP
  obtain ⟨K,_,hNorm⟩ := exists_physicalScalar_anisotropicNorm_bound u ρ η₀ η δ hδ hρ hρu hη₀ hη
  obtain ⟨hV,hSum,_⟩ := hNorm S V M hM.le hS hSP hSR hCap
  exact ⟨hV,hSum⟩

end PeriodicAcoustic.Class70
