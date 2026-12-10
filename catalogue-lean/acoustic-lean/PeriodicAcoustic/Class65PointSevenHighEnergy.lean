import PeriodicAcoustic.Class65SevenInteriorAxial0
import PeriodicAcoustic.Class65SevenInteriorAxial1
import PeriodicAcoustic.Class65SevenInteriorAxial2
import PeriodicAcoustic.Class65SevenInteriorAxial3
import PeriodicAcoustic.Class65SevenInteriorAxial4
import PeriodicAcoustic.Class65SevenInteriorAxial5
import PeriodicAcoustic.Class65SevenInteriorAxial6
import PeriodicAcoustic.Class65SevenInteriorAxial7
import PeriodicAcoustic.Class65SevenInteriorAxial8
import PeriodicAcoustic.Class65SevenInteriorAxial9

/-! The literal Class 65 high-energy comparison at the fixed height. -/

open Set

namespace PeriodicAcoustic.Class65.DetuningRegime

theorem sevenInteriorBlock_checked (a b : Fin 10) : pointSeven.interiorBlockDecision a b = true := by
  fin_cases a
  · exact sevenInteriorAxial0 b
  · exact sevenInteriorAxial1 b
  · exact sevenInteriorAxial2 b
  · exact sevenInteriorAxial3 b
  · exact sevenInteriorAxial4 b
  · exact sevenInteriorAxial5 b
  · exact sevenInteriorAxial6 b
  · exact sevenInteriorAxial7 b
  · exact sevenInteriorAxial8 b
  · exact sevenInteriorAxial9 b

theorem sevenInterior_checked (i : Fin pointSeven.grid.size)
    (hi : (pointSeven.grid.row i).2.natAbs ≤ pointSeven.checkedLayers) :
    pointSeven.interiorRowCheck (pointSeven.grid.row i) :=
  pointSeven.interiorCheck_of_blockDecisions sevenInteriorBlock_checked i hi

theorem not_flat_seven_of_horizontalSquaresAvoid {e β : ℝ}
    (hβ : Class62.HorizontalSquaresAvoid e 133 15 β) :
    ¬ Flat Class49.tensor.field (Class56.physicalScale*e) :=
  pointSeven.not_flat_of_normalizedPencil_injective e (zeroVerticalPhase β)
    (pointSeven.normalizedPencil_injective_of_interior_check sevenInterior_checked hβ)

theorem noFlatOn_seven_highEnergy :
    NoFlatOn Class49.tensor.field (Ici (87856*Real.pi^2)) := by
  have hScale : Class56.physicalScale*(21964 : ℝ) = 87856*Real.pi^2 := by
    unfold Class56.physicalScale
    ring
  rw [← hScale]
  exact pointSeven.noFlatOn_highEnergy_of_interior_check sevenInterior_checked

end PeriodicAcoustic.Class65.DetuningRegime
