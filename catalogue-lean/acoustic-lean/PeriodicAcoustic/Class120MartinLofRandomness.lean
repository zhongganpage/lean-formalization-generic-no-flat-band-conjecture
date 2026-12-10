import PeriodicAcoustic.Class120LiteralRandomness
import PeriodicAcoustic.EffectiveMartinLofClosedNull

/-! Martin-Löf randomness implies the whole-vector Class 120 conclusion. -/

open Set

namespace PeriodicAcoustic.Class120

open EffectiveCoefficients

/-- An elliptic tensor whose whole independent Fourier coefficient
vector is Martin-Löf random has no flat energy. -/
theorem literal_noFlatOn_of_martinLofRandom {n : ℕ}
    (S : Finset Index) (hzero : 0 ∉ S) (order : Fin n ≃ RealFourierCoordinate S)
    {v : Fin n → ℝ} (hv : v ∈ enumeratedAdmissible S hzero order) (hr : MartinLofRandom v) :
    NoFlatOn (enumeratedTensor S hzero order v).field univ :=
  literal_noFlatOn_of_kurtzRandom S hzero order hv (kurtzRandom_of_martinLofRandom hr)

end PeriodicAcoustic.Class120
