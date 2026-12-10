import PeriodicAcoustic.Class62VerifiedEndpoint
import PeriodicAcoustic.Class62LiteralArcWindow

/-! The literal 590-row certificate gives the claimed physical windows. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class62

theorem noFlatOn_sharpenedArcWindow_literal :
    NoFlatOn Class49.tensor.field physicalSharpenedArcWindow :=
  noFlatOn_sharpenedArcWindow_of_interior_certificate sharpenedInteriorRowsChecked_literal

theorem noFlatOn_preliminaryCutoff_literal :
    NoFlatOn Class49.tensor.field (Ici (578316*Real.pi^2)) :=
  noFlatOn_preliminaryCutoff_of_interior_certificate sharpenedInteriorRowsChecked_literal

theorem noFlatOn_preliminaryArcWindow_literal :
    NoFlatOn Class49.tensor.field physicalPreliminaryArcWindow :=
  noFlatOn_preliminaryArcWindow_of_interior_certificate sharpenedInteriorRowsChecked_literal

theorem exists_open_noFlat_window_near_sharpened_example_literal :
    ∃ U : Set ℝ, IsOpen U ∧ Class56.physicalScale*energyAtRadiusSum 293 12 306 ∈ U ∧
      U ⊆ Iio (372664*Real.pi^2) ∧ NoFlatOn Class49.tensor.field U :=
  exists_open_noFlat_window_near_sharpened_example sharpenedInteriorRowsChecked_literal

theorem exists_open_noFlat_window_near_preliminary_example_literal :
    ∃ U : Set ℝ, IsOpen U ∧ Class56.physicalScale*energyAtRadiusSum 368 12 381 ∈ U ∧
      U ⊆ Iio (578316*Real.pi^2) ∧ NoFlatOn Class49.tensor.field U :=
  exists_open_noFlat_window_near_preliminary_example sharpenedInteriorRowsChecked_literal

end PeriodicAcoustic.Class62
