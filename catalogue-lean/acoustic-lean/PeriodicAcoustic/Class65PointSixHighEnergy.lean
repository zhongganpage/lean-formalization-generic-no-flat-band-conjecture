import PeriodicAcoustic.Class65SixInteriorAxial0
import PeriodicAcoustic.Class65SixInteriorAxial1
import PeriodicAcoustic.Class65SixInteriorAxial2
import PeriodicAcoustic.Class65SixInteriorAxial3
import PeriodicAcoustic.Class65SixInteriorAxial4
import PeriodicAcoustic.Class65SixInteriorAxial5
import PeriodicAcoustic.Class65SixInteriorAxial6
import PeriodicAcoustic.Class65SixInteriorAxial7
import PeriodicAcoustic.Class65SixInteriorAxial8
import PeriodicAcoustic.Class65SixInteriorAxial9

/-! The literal Class 65 high-energy comparison at the fixed height. -/

open Set

namespace PeriodicAcoustic.Class65.DetuningRegime

theorem sixInteriorBlock_checked (a b : Fin 10) : pointSix.interiorBlockDecision a b = true := by
  fin_cases a
  · exact sixInteriorAxial0 b
  · exact sixInteriorAxial1 b
  · exact sixInteriorAxial2 b
  · exact sixInteriorAxial3 b
  · exact sixInteriorAxial4 b
  · exact sixInteriorAxial5 b
  · exact sixInteriorAxial6 b
  · exact sixInteriorAxial7 b
  · exact sixInteriorAxial8 b
  · exact sixInteriorAxial9 b

theorem sixInterior_checked (i : Fin pointSix.grid.size)
    (hi : (pointSix.grid.row i).2.natAbs ≤ pointSix.checkedLayers) :
    pointSix.interiorRowCheck (pointSix.grid.row i) :=
  pointSix.interiorCheck_of_blockDecisions sixInteriorBlock_checked i hi

theorem not_flat_six_of_horizontalSquaresAvoid {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e 104 8 β) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) :=
  pointSix.not_flat_of_normalizedPencil_injective e (zeroVerticalPhase β)
    (pointSix.normalizedPencil_injective_of_interior_check sixInterior_checked hβ)

theorem noFlatOn_six_highEnergy :
    NoFlatOn Class49.tensor.field (Ici (50372*Real.pi^2)) := by
  have hScale : Class56.physicalScale*(12593 : ℝ) = 50372*Real.pi^2 := by
    unfold Class56.physicalScale
    ring
  rw [← hScale]
  exact pointSix.noFlatOn_highEnergy_of_interior_check sixInterior_checked

end PeriodicAcoustic.Class65.DetuningRegime
