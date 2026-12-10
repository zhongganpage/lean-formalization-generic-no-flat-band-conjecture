import PeriodicAcoustic.BlochFormDecomposition
import PeriodicAcoustic.BlochWavepacketCore

/-! Full Euclidean weak form-domain decomposition and the no-flat-band
implication for the Euclidean point spectrum. -/

noncomputable section

open MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 900000 in
/-- The elementary shifted Fourier tests have actual inverse images in the
closed Euclidean form domain. -/
theorem blochIndicatorTestsInCore : BlochIndicatorTestsInCore := by
  intro s hs n
  let g : CellL2 := indicatorConstLp 2 hs (measure_ne_top volume s) (1 : ℂ)
  obtain ⟨F, hF, hb⟩ := exists_wholeSpaceForm_mode_section n g
  refine ⟨F, hF, funext (fun j => ?_)⟩
  apply Lp.ext
  filter_upwards [hb, phaseGraphSectionMap_indicator_ae hs n,
    @indicatorConstLp_coeFn _ _ _ 2 (volume : Measure Cell) _ s hs (measure_ne_top volume s) (1 : ℂ)]
    with q hB hp hg
  rw [hB j, hp j, show g q = _ from hg]
  by_cases hq : q ∈ s <;> simp [hq]

/-- The Bloch transform maps the Euclidean form graph onto precisely the
sections that belong to the physical shifted graph almost everywhere. -/
theorem wholeSpaceClosedForm_iff_blochGraph (F : WholeSpaceFormData) :
    F ∈ wholeSpaceClosedForm ↔ ∀ᵐ q : Cell ∂volume, ∃ w : formGraph (blochPhaseLift q),
      ∀ i, blochFormData F i q = w.1 i :=
  mem_wholeSpaceClosedForm_iff_blochGraph blochIndicatorTestsInCore F

/-- Absence of an eigenvalue at one real Bloch phase implies the absence
of that eigenvalue in the Euclidean weak (H^1) equation. -/
theorem not_wholeSpaceWeakPresent (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (E : ℝ) (hmiss : ∃ k, ¬ Present A k E) :
    ¬ WholeSpaceWeakPresent A hA E :=
  not_wholeSpaceWeakPresent_of_omitted A hA a ha hell E blochIndicatorTestsInCore hmiss

theorem not_wholeSpaceWeakPresent_on_noFlatOn (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (I : Set ℝ) (h : NoFlatOn A I) (E : ℝ) (hE : E ∈ I) :
    ¬ WholeSpaceWeakPresent A hA E :=
  not_wholeSpaceWeakPresent A hA a ha hell E (h E hE)

end PeriodicAcoustic
