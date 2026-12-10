import PeriodicAcoustic.Class52FullFibreTransfer
import PeriodicAcoustic.Class52WindowEndpointTransfer

/-! Assembly of the connected physical Class 52 window from its finite
endpoint inertia certificates. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Class52

/-- The only remaining inputs are the checked finite endpoint inertias
for the fourteen literal rows. -/
theorem noFlatOn_Class52_of_certified_endpointInertias
    (hRows : ∀ i : Fin 14, (windowRow i).EndpointInertia) :
    NoFlatOn Class49.tensor.field (Icc 0 ((149/10 : ℝ)*Real.pi^2)) :=
  noFlatOn_Class52_of_endpointInertia hRows
    (fun k E hk hAbs => exists_not_present_of_meanZero_absent k hk E hAbs)

end PeriodicAcoustic.Class52
