import PeriodicAcoustic.RationalSchurFromOmission
import PeriodicAcoustic.RationalSchurTrialDensity
import PeriodicAcoustic.RationalSchurGramExtraction

/-! Every omitting rational complex phase gives a passing Gaussian-rational
trial. At a rational normalized energy its certificate is fully finite. -/

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

set_option maxHeartbeats 1500000 in
theorem exists_rationalTrial_of_complex_omission (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (a upper h : ℚ) (t : ℝ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (ht : t ≤ (h : ℝ))
    (hO : ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t) (rationalPhysicalComplexPhase q)) :
    ∃ (S F : Finset Index) (hFS : Disjoint F S) (W : ComparableFourierWeight) (X : SchurTrial S F) (m : ℝ),
      (∀ n ∉ S, W.weight n = fourierEnergyUnit *
        (rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n : ℝ)) ∧
      0 < m ∧ MassWeightedPasses A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t)
        (rationalPhysicalComplexPhase q) S W (weightedRightTrialOfRaw W S (X.rawRight hFS))
        (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m := by
  obtain ⟨S,F,W,R,L,m,hFS,hR,hL,hW,_,hpass⟩ :=
    A.exists_finite_raw_trial_of_omission_with_rational_floor q a upper h t ha hell hupper ht hO
  obtain ⟨X,m',hm',hpass'⟩ := exists_rationalTrial_of_massWeightedPasses A.toTrig.field A.toTrig.boundedField
    (fourierEnergyUnit*t) (rationalPhysicalComplexPhase q) S F hFS W R L hR hL hpass
  exact ⟨S,F,hFS,W,X,m',hW,hm',hpass'⟩

/-- For rational tensor, phase, energy, and ellipticity bounds, the exact
point checker succeeds precisely when the phase omits that energy. The
cap is arbitrary subject to lying at or above the energy. -/
theorem complex_omission_iff_exists_schurPointWitness (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (a upper h e : ℚ) (ha : 0 < a) (he : e ≤ h)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2)) :
    (¬ ComplexPresent A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*(e : ℝ)) (rationalPhysicalComplexPhase q)) ↔
      ∃ (S F : Finset Index) (X : SchurTrial S F) (c : SchurPointWitness S),
        Disjoint F S ∧ A.schurPointPasses q a upper h e X c = true := by
  constructor
  · intro hO
    obtain ⟨S,F,hFS,W,X,m,hW,_,hpass⟩ :=
      A.exists_rationalTrial_of_complex_omission q a upper h e ha hell hupper (by exact_mod_cast he) hO
    obtain ⟨c,hc⟩ := A.exists_schurPointWitness_of_massWeightedPasses q e X hFS W a upper h ha he hW m hpass
    exact ⟨S,F,X,c,hFS,hc⟩
  · rintro ⟨S,F,X,c,hFS,hc⟩
    exact A.not_complexPresent_of_schurPointPasses q a upper h e X c hFS hell hupper hc

end PeriodicAcoustic.RationalTrigTensor
