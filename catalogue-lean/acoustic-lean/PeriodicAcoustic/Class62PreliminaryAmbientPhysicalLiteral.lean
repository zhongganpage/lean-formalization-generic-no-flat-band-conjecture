import PeriodicAcoustic.Class62PreliminaryAmbientPhysicalWindows
import PeriodicAcoustic.Class62PreliminaryVerifiedEndpoint

/-! The original preliminary physical exclusions with its literal
integer certificate discharged by the ordinary kernel. -/

noncomputable section

open Set UnitAddTorus

namespace PeriodicAcoustic.Class62

open Class59 Class65

theorem noFlatOn_preliminaryCutoff_of_literal_preliminaryWitness :
    NoFlatOn Class49.tensor.field (Ici (578316*Real.pi^2)) :=
  noFlatOn_preliminaryCutoff_of_preliminary_check checkPreliminaryStoredWitness_literal

theorem noFlatOn_preliminaryArcWindow_of_literal_preliminaryWitness :
    NoFlatOn Class49.tensor.field physicalPreliminaryArcWindow :=
  noFlatOn_preliminaryArcWindow_of_preliminary_check checkPreliminaryStoredWitness_literal

#print axioms noFlatOn_preliminaryCutoff_of_literal_preliminaryWitness
#print axioms noFlatOn_preliminaryArcWindow_of_literal_preliminaryWitness

end PeriodicAcoustic.Class62
