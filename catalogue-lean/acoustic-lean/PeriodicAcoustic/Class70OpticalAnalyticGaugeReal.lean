import PeriodicAcoustic.Class70OpticalAnalyticTransport
import PeriodicAcoustic.Class70GaugeRealRestriction
import PeriodicAcoustic.Class70GaugeStripCaps

/-! The optical analytic symbol restricts to the actual weak-form
potential and admits a finite fixed-energy bound on an inner strip. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem independentOpticalAnalyticSymbol_eq_physical_at_real
    (q α : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (f a : Cell → ℝ) (A : Field) (E : ℝ)
    (U : Set (Fin 3 → ℂ)) (hU : ∀ y : Phase, complexPhasePoint y ∈ U)
    (hq : AnalyticOnNhd ℂ q U) (hRe : ∀ x ∈ U, 0 < (q x).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun x => B x i j) U)
    (hFreal : ∀ y : Phase, analyticHalfDensity q (complexPhasePoint y) = (f (torusProjection y) : ℂ))
    (hBreal : ∀ y : Phase, ∀ i j, B (complexPhasePoint y) i j = (A (torusProjection y) i j : ℂ))
    (hAreal : ∀ y : Phase, α (complexPhasePoint y) = (a (torusProjection y) : ℂ))
    (y : Phase) :
    independentOpticalAnalyticSymbol q α B E (complexPhasePoint y) =
      (-(E : ℂ))/(a (torusProjection y) : ℂ) -
        (∑ i, scalarMomentum i (scalarPhysicalFlux A f i) (torusProjection y))/(f (torusProjection y) : ℂ) := by
  unfold independentOpticalAnalyticSymbol
  rw [stretchedGaugeAnalyticSymbol_eq_physical_at_real q B f A 0 U hU hq hRe hB hFreal hBreal,
    hAreal]
  simp only [Complex.ofReal_zero,neg_zero,zero_div,zero_sub,neg_div]
  ring

theorem exists_independentOpticalAnalyticSymbol_strip_bound
    (q α : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ)
    (E : ℝ) (w ρ : Fin 3 → ℝ) (hWidth : ∀ j, ρ j < w j)
    (hq : AnalyticOnNhd ℂ q (coordinateStrip w))
    (hRe : ∀ x ∈ coordinateStrip w, 0 < (q x).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun y => B y i j) (coordinateStrip w))
    (hqPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      q (z+(fun j => (n j : ℂ))) = q z)
    (hBPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      B (z+(fun j => (n j : ℂ))) = B z)
    (m : ℝ) (hm : 0 < m)
    (hα : ∀ z ∈ coordinateStrip w, m ≤ (α z).re) :
    ∃ M > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) →
      ‖independentOpticalAnalyticSymbol q α B E z‖ ≤ M := by
  obtain ⟨M,hM,hMcap⟩ := exists_stretchedGaugeAnalyticSymbol_strip_bound
    q B 0 w ρ hWidth hq hRe hB hqPer hBPer
  refine ⟨M+|E|/m,add_pos_of_pos_of_nonneg hM (div_nonneg (abs_nonneg _) hm.le),?_⟩
  intro z hz
  have hz' : z ∈ coordinateStrip w := fun j => (hz j).trans_lt (hWidth j)
  have hDen : m ≤ ‖α z‖ := (hα z hz').trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hVal : ‖(E : ℂ)/α z‖ ≤ |E|/m := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hDen
  exact (norm_sub_le _ _).trans (add_le_add (hMcap z hz) hVal)

end PeriodicAcoustic.Class70

