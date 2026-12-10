import PeriodicAcoustic.EtaRationalSchur
import PeriodicAcoustic.RationalSchurWindowSearch

/-! Exact window search for the literal family at a fixed rational
amplitude, with both form bounds supplied by computations on that input. -/

open Set

namespace PeriodicAcoustic.Inertia.R159

def etaRationalFloor (η : ℚ) : ℚ :=
  min (1/50) (1-|η|)

theorem etaRationalFloor_pos {η : ℚ} (hη : |η| < 1) : 0 < etaRationalFloor η :=
  lt_min (by norm_num) (sub_pos.mpr hη)

theorem etaRationalFloor_elliptic (η : ℚ) :
    RealElliptic (etaRationalTensor η).toTrig.field (etaRationalFloor η : ℝ) := by
  rw [etaRationalTensor_field_eq]
  simpa [etaRationalFloor] using etaField_elliptic (η : ℝ)

/-- A panel search at the literal rational amplitude, with original
physical energies. The termination proof for this window is erased. -/
def etaField_searchWindowOfNoFlat (η lo hi : ℚ) (hη : |η| < 1) (horder : lo ≤ hi)
    (h : NoFlatOn (etaField (η : ℝ))
      (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ)))) :
    {panel : List RationalTrigTensor.RawSchurInterval //
      RationalTrigTensor.RawSchurInterval.panelCheck (etaRationalTensor η) (etaRationalFloor η)
        (etaRationalTensor η).rationalUpperBound lo hi panel = true} :=
  RationalTrigTensor.RawSchurInterval.searchWindowOfNoFlat (etaRationalTensor η)
    (etaRationalFloor_pos hη) horder (etaRationalFloor_elliptic η)
    (etaRationalTensor η).rationalUpperBound_spec (etaRationalTensor_field_eq η ▸ h)

/-- An unconditional terminating search for exact certificates on closed
low-energy windows of the literal family at rational amplitudes. -/
def etaField_searchLowWindow (η hi : ℚ) (hη : |η| < 1) (hlo : 0 ≤ hi) (hhi : hi < 101/200) :
    {panel : List RationalTrigTensor.RawSchurInterval //
      RationalTrigTensor.RawSchurInterval.panelCheck (etaRationalTensor η) (etaRationalFloor η)
        (etaRationalTensor η).rationalUpperBound 0 hi panel = true} :=
  etaField_searchWindowOfNoFlat η 0 hi hη hlo (by
    intro E hE
    let e := E/fourierEnergyUnit
    have he : e ≤ (hi : ℝ) := (div_le_iff₀ fourierEnergyUnit_pos).mpr
      (by simpa only [mul_comm] using hE.2)
    have hη' : |(η : ℝ)| ≤ 1 := by exact_mod_cast hη.le
    have hhiCast : (hi : ℝ) < ((101/200 : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
    have hhi' : (hi : ℝ) < 101/200 := by simpa only [Rat.cast_div, Rat.cast_ofNat] using hhiCast
    have hE' : Class49.energy e = E := by
      change fourierEnergyUnit*(E/fourierEnergyUnit) = E
      rw [mul_comm,div_mul_cancel₀ _ fourierEnergyUnit_pos.ne']
    exact ⟨corner,hE' ▸ etaField_omitted_corner (η : ℝ) hη' e (he.trans_lt hhi')⟩)

end PeriodicAcoustic.Inertia.R159
