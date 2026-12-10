import PeriodicAcoustic.AxialPathGenericity
import PeriodicAcoustic.EtaCorner

/-! The single-entry adjustment theorem for the literal trace-free
benchmark family. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Inertia.R159

/-- At each prescribed elliptic amplitude, including 1/10, an arbitrarily
small constant diagonal increase gives all-energy omission. -/
theorem etaField_exists_small_positive_axial_adjustment (η : ℝ) (hη : |η| < 1) (j : Fin 3)
    (ε : ℝ) (hε : 0 < ε) : ∃ s ∈ Ioo (0 : ℝ) ε,
    NoFlatOn (affineField (etaField η) (axialStiffnessField j) s) univ :=
  exists_small_positive_axial_adjustment (etaField η) (etaField_bounded η) (etaField_symmetric η)
    (lt_min (by norm_num) (sub_pos.mpr hη)) (etaField_elliptic η) j hε

end PeriodicAcoustic.Inertia.R159
