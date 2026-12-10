import PeriodicAcoustic.Class62PreliminaryAmbientPhysical
import PeriodicAcoustic.Class62LiteralArcWindow

/-! The preliminary cutoff and phase windows from the preliminary
integer witness itself. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

open Class59 Class65

theorem not_flat_of_preliminary_checked {e θ : ℝ}
    (hθ : HorizontalSquaresAvoid e 368 12 θ)
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) := by
  apply Class59.not_flat_of_normalizedPencil_injective e (zeroVerticalPhase θ)
  apply normalizedPencil_injective_of_physical_strictComparison e (zeroVerticalPhase θ)
    (997555/1000000) (by norm_num)
  exact preliminary_physical_comparison_of_checked hθ hc

theorem noFlatOn_preliminaryCutoff_of_preliminary_check
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true) :
    NoFlatOn Class49.tensor.field (Ici (578316*Real.pi^2)) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E/Class56.physicalScale
  have he : (144579 : ℝ) ≤ e := by
    apply (le_div_iff₀ Class56.physicalScale_pos).mpr
    rw [show (144579 : ℝ)*Class56.physicalScale = 578316*Real.pi^2 by
      unfold Class56.physicalScale
      ring]
    exact hE
  obtain ⟨θ,_,hθ⟩ := exists_preliminary_horizontalPhase he
  have hE' : Class56.physicalScale*e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hE']
  exact not_flat_of_preliminary_checked hθ hc

theorem noFlatOn_preliminaryArcWindow_of_preliminary_check
    (hc : checkPreliminaryWitness preliminaryRows preliminaryStoredWitness = true) :
    NoFlatOn Class49.tensor.field physicalPreliminaryArcWindow := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE
  let e := E/Class56.physicalScale
  have he : e ∈ horizontalArcWindow 368 12 := hE
  have hGap : 380/squareBandRadiusSum 368 12 e <
      1-phaseIntegerDistance (squareBandRadiusSum 368 12 e) := by
    simpa only [show (368 : ℝ)+12 = 380 by norm_num] using he.2
  obtain ⟨θ,_,hθ⟩ := exists_preliminary_horizontalPhase_of_arcGap he.1 hGap
  have hE' : Class56.physicalScale*e = E := by
    unfold e
    field_simp [Class56.physicalScale_pos.ne']
  rw [← hE']
  exact not_flat_of_preliminary_checked hθ hc

#print axioms noFlatOn_preliminaryCutoff_of_preliminary_check
#print axioms noFlatOn_preliminaryArcWindow_of_preliminary_check

end PeriodicAcoustic.Class62
