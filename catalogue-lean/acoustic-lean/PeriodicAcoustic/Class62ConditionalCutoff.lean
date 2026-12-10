import PeriodicAcoustic.Class62PhysicalRowEndpoint
import PeriodicAcoustic.Class62HorizontalDetuning

/-! The Class 62 phase selection gives the announced physical energy
bands once the literal sharpened matrix dominates the removed term. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

open Class59 Class65

theorem not_flat_of_sharpened_detuning_comparison (e β : ℝ)
    (hError : ∀ u : formGraph 0, normalizedPencil e (zeroVerticalPhase β) u = 0 →
      -secondCenterPairing u ≤ (989344/1000000 : ℝ) * signedCorePhysical (formGraphValue 0 u)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply Class59.not_flat_of_normalizedPencil_injective e (zeroVerticalPhase β)
  exact normalizedPencil_injective_of_physical_strictComparison e (zeroVerticalPhase β)
    (989344/1000000) (by norm_num) hError

/-- Precise physical cutoff conditional on the sharpened normalized
kernel error estimate at the selected detuned phase. -/
theorem noFlatOn_sharpenedCutoff_of_physical_comparison
    (hError : ∀ e β : ℝ, HorizontalSquaresAvoid e 293 12 β →
      ∀ u : formGraph 0, normalizedPencil e (zeroVerticalPhase β) u = 0 →
        -secondCenterPairing u ≤ (989344/1000000 : ℝ) * signedCorePhysical (formGraphValue 0 u)) :
    NoFlatOn Class49.tensor.field (Ici (372664*Real.pi^2)) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E / Class56.physicalScale
  have he : (93166 : ℝ) ≤ e := by
    apply (le_div_iff₀ Class56.physicalScale_pos).mpr
    rw [show (93166 : ℝ)*Class56.physicalScale = 372664*Real.pi^2 by
      unfold Class56.physicalScale
      ring]
    exact hE
  obtain ⟨β,_,hβ⟩ := exists_sharpened_horizontalPhase he
  have hScale : Class56.physicalScale * e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hScale]
  exact not_flat_of_sharpened_detuning_comparison e β (hError e β hβ)

/-- The same physical comparison also applies in each strict arc-gap
window of the sharpened horizontal detuning. -/
theorem not_flat_of_sharpened_arcGap_of_physical_comparison (e : ℝ) (he : 293 < e)
    (hGap : let s := squareBandRadiusSum 293 12 e; 305/s < 1-phaseIntegerDistance s)
    (hError : ∀ β : ℝ, HorizontalSquaresAvoid e 293 12 β →
      ∀ u : formGraph 0, normalizedPencil e (zeroVerticalPhase β) u = 0 →
        -secondCenterPairing u ≤ (989344/1000000 : ℝ) * signedCorePhysical (formGraphValue 0 u)) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  obtain ⟨β,_,hβ⟩ := exists_sharpened_horizontalPhase_of_arcGap he hGap
  exact not_flat_of_sharpened_detuning_comparison e β (hError β hβ)

end PeriodicAcoustic.Class62

