import PeriodicAcoustic.UniformApproximationNamedEnumeration
import PeriodicAcoustic.UniformApproximationAffineExceptions
import PeriodicAcoustic.UniformApproximationExceptionComputation
import PeriodicAcoustic.UniformApproximationCommonSupport

/-! Pointwise computability of the exceptional amplitudes of an effectively
approximated affine tensor family. -/

open Set UnitAddTorus

namespace PeriodicAcoustic.UniformAffineChecker

open Inertia.R159

attribute [local instance] circleHaarMeasureSpace

/-- The primitive arithmetic, canonical rectangle enumeration and analytic
exception isolation give the actual computable real name at a flat parameter. -/
theorem hasComputableSignedRationalName_of_namedAffine_flat
    (A C : Field) (name : AffineReferenceName A C) (ex : AffineExecutableName name)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    (hbase : ∃ a > 0, RealElliptic A a) (hanchor : NoFlatOn A univ)
    {s E : ℝ} (hs : s ∈ incrementEllipticityDomain A C)
    (hflat : Flat (affineField A C s) E) : HasComputableSignedRationalName s := by
  exact UniformAffineCover.hasComputableSignedRationalName_of_affine_anchor A C
    (continuous_boundedField hA) (continuous_boundedField hC)
    (isOpen_natural_affine_domain A C hC)
    (UniformAffineCover.incrementDomain_ordConnected A C).isPreconnected
    (UniformAffineCover.zero_mem_incrementDomain A C hbase) hSym (fun _ ht => ht) hanchor
    namedAffineBox (namedAffinePass ex) (namedAffinePass_sound A C name ex hA hC hSym)
    (namedAffinePass_locallyComplete_naturalDomain A C name ex hA hC hSym)
    (UniformAffineCover.computablePred_exceptionCodeCheck namedAffineBox (namedAffinePass ex)
      computable_namedAffineBox_endpoints (computable_namedAffinePass ex)) hs hflat

/-- Every prescribed noncomputable admissible amplitude of a named
affine family with an all-energy anchor is nonflat at all energies. -/
theorem noFlatOn_of_noncomputable_namedAffine_parameter
    (A C : Field) (name : AffineReferenceName A C) (ex : AffineExecutableName name)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    (hbase : ∃ a > 0, RealElliptic A a) (hanchor : NoFlatOn A univ)
    {s : ℝ} (hs : s ∈ incrementEllipticityDomain A C) (hnc : ¬ HasComputableSignedRationalName s) :
    NoFlatOn (affineField A C s) univ := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E _ hflat
  exact hnc (hasComputableSignedRationalName_of_namedAffine_flat A C name ex hA hC hSym
    hbase hanchor hs hflat)

/-- Separate canonical names for the intercept, direction and certified
errors suffice. The reference table at a rational amplitude is generated
by the common-support compiler. -/
theorem hasComputableSignedRationalName_of_commonSupportAffine_flat
    {A C : Field} (p : CommonSupportAffineApproximants A C)
    (hI : Computable (fun n => encodeTensorCoefficients (p.intercept n)))
    (hD : Computable (fun n => encodeTensorCoefficients (p.direction n)))
    (hδA : Computable (fun n => Encodable.encode (p.errorA n)))
    (hδC : Computable (fun n => Encodable.encode (p.errorC n)))
    (hM : Computable (fun n => Encodable.encode (p.directionBound n)))
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (hC : ∀ i j, Continuous (fun x => C x i j))
    (hSym : ∀ s x i j, affineField A C s x i j = affineField A C s x j i)
    (hbase : ∃ a > 0, RealElliptic A a) (hanchor : NoFlatOn A univ)
    {s E : ℝ} (hs : s ∈ incrementEllipticityDomain A C)
    (hflat : Flat (affineField A C s) E) : HasComputableSignedRationalName s :=
  hasComputableSignedRationalName_of_namedAffine_flat A C p.toReferenceName
    (p.toExecutableNameOfCanonicalCodes hI hD hδA hδC hM) hA hC hSym hbase hanchor hs hflat

end PeriodicAcoustic.UniformAffineChecker
