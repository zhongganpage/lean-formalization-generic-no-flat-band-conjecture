import PeriodicAcoustic.Class62InteriorSliceDecider
import Class62LiteralRowProofs.Class62VerifiedAxial0
import Class62LiteralRowProofs.Class62VerifiedAxial1
import Class62LiteralRowProofs.Class62VerifiedAxial2
import Class62LiteralRowProofs.Class62VerifiedAxial3
import Class62LiteralRowProofs.Class62VerifiedAxial4
import Class62LiteralRowProofs.Class62VerifiedAxial5
import Class62LiteralRowProofs.Class62VerifiedAxial6
import Class62LiteralRowProofs.Class62VerifiedAxial7
import Class62LiteralRowProofs.Class62VerifiedAxial8
import Class62LiteralRowProofs.Class62VerifiedAxial9

namespace PeriodicAcoustic.Class62

theorem sharpenedInteriorRowsChecked_literal : sharpenedInteriorRowsChecked := by
  apply sharpenedInteriorRowsChecked_of_axial_slices
  intro a j
  fin_cases a
  · exact sharpenedVerifiedAxial0 j
  · exact sharpenedVerifiedAxial1 j
  · exact sharpenedVerifiedAxial2 j
  · exact sharpenedVerifiedAxial3 j
  · exact sharpenedVerifiedAxial4 j
  · exact sharpenedVerifiedAxial5 j
  · exact sharpenedVerifiedAxial6 j
  · exact sharpenedVerifiedAxial7 j
  · exact sharpenedVerifiedAxial8 j
  · exact sharpenedVerifiedAxial9 j

theorem noFlatOn_sharpenedCutoff_literal :
    NoFlatOn Class49.tensor.field (Set.Ici (372664 * Real.pi^2)) :=
  noFlatOn_sharpenedCutoff_of_interior_certificate sharpenedInteriorRowsChecked_literal

#print axioms noFlatOn_sharpenedCutoff_literal

end PeriodicAcoustic.Class62
