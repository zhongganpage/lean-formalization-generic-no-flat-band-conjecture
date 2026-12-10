import PeriodicAcoustic.EtaRectangleCheckCode
import PeriodicAcoustic.EtaPrescribedNoncomputable

/-! Discharge the machine-model premise of the literal halting-amplitude
theorem by the exact finite rectangle implementation. -/

namespace PeriodicAcoustic.Inertia.R159

/-- The actual canonical search test is computable in Mathlib's model. -/
theorem etaCanonicalExceptionCheck_computable (n : ℕ) (J : ℚ × ℚ) :
    ComputablePred (fun p : ℕ × ℕ => etaCanonicalExceptionCheck n J p.1 p.2 = true) :=
  etaCanonicalExceptionCheck_computable_of_rectangleCode primrec_etaRectangleCheckCode
    etaRectangleCheckCode_encode n J

/-- The specified noncomputable amplitude has no flat energy, with the
archived Class 49 all-energy result as its explicit mathematical anchor. -/
theorem etaHalting_noFlat (hanchor : NoFlatOn Class49.tensor.field Set.univ) :
    NoFlatOn (etaField etaHalting) Set.univ :=
  etaHalting_noFlat_of_rectangleCode hanchor primrec_etaRectangleCheckCode etaRectangleCheckCode_encode

/-- Every exceptional amplitude in the literal elliptic interval has a
computable signed rational name. -/
theorem etaFlat_hasComputableSignedRationalName (hanchor : NoFlatOn Class49.tensor.field Set.univ)
    {η E : ℝ} (hη : |η| < 1) (hflat : Flat (etaField η) E) : HasComputableSignedRationalName η :=
  etaFlat_hasComputableSignedRationalName_of_rectangleCode hanchor primrec_etaRectangleCheckCode
    etaRectangleCheckCode_encode hη hflat

/-- Every prescribed noncomputable real in the literal elliptic interval
gives all-energy exclusion. -/
theorem etaField_noFlat_of_noComputableSignedRationalName (hanchor : NoFlatOn Class49.tensor.field Set.univ)
    {η : ℝ} (hη : |η| < 1) (hname : ¬ HasComputableSignedRationalName η) :
    NoFlatOn (etaField η) Set.univ :=
  etaField_noFlat_of_noComputableSignedRationalName_of_rectangleCode hanchor primrec_etaRectangleCheckCode
    etaRectangleCheckCode_encode hη hname

end PeriodicAcoustic.Inertia.R159
