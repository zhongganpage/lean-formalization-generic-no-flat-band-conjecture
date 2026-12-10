import PeriodicAcoustic.MassWeightedPassingTrials
import PeriodicAcoustic.RationalSchurPoint

/-! Starting from physical omission at a rational phase, select a
positive rational Fourier floor and finite passing trial columns. -/

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

set_option maxHeartbeats 1900000 in
/-- At any real normalized energy omitted by the stated rational phase,
choose a finite cutoff and a weighted physical trial with the rational
sharp exterior metric from the cap `h`. -/
theorem exists_finite_raw_trial_of_omission_with_rational_floor (A : RationalTrigTensor)
    (q : Fin 3 → GaussianRat) (a upper h : ℚ) (t : ℝ) (ha : 0 < a)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (ht : t ≤ (h : ℝ))
    (hO : ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t) (rationalPhysicalComplexPhase q)) :
    ∃ (S F : Finset Index) (W : ComparableFourierWeight)
      (R L : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S) (m : ℝ),
      Disjoint F S ∧ (∀ v, ExteriorFourierSupported F (R v)) ∧ (∀ v, ExteriorFourierSupported F (L v)) ∧
      (∀ n ∉ S, W.weight n = fourierEnergyUnit *
        (rationalSharpExteriorWeight a upper h (fun j => (q j).re) (fun j => (q j).im) n : ℝ)) ∧
      0 < m ∧ MassWeightedPasses A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t)
        (rationalPhysicalComplexPhase q) S W (weightedRightTrialOfRaw W S R) (weightedLeftTrialOfRaw W S L) m := by
  let k := physicalPhase (fun j => ((q j).re : ℝ))
  let b := physicalPhase (fun j => ((q j).im : ℝ))
  let B := (upper : ℝ) * ∑ j, (b j)^2
  let H := fourierEnergyUnit * (h : ℝ)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨K, hK⟩ := exists_cube_reference_le_sharpWeight har k B H
  have hpos (n : Index) (hn : n ∉ modeCube K) : 0 < sharpExteriorFourierWeight (a : ℝ) k B H n :=
    (mul_pos (by positivity : 0 < (a : ℝ)/4) (referenceFourierWeight_pos n)).trans_le (hK n hn)
  have hE : fourierEnergyUnit*t ≤ H := mul_le_mul_of_nonneg_left ht fourierEnergyUnit_pos.le
  obtain ⟨W,hW,D,hD,_⟩ := exists_sharpWeightedExterior_inverse A.toTrig.field A.toTrig.boundedField
    A.toTrig.field_symmetric har hell k b (imaginaryPhaseQuadratic_le_of_upper _ b hupper) hE (modeCube K) hpos
  have hphase : phaseWithImaginaryPart k b = rationalPhysicalComplexPhase q :=
    (rationalPhysicalComplexPhase_eq_split q).symm
  rw [hphase] at hD
  obtain ⟨F,R,L,m,hFS,hR,hL,hm,hpass⟩ := exists_finite_raw_massWeighted_passingTrial_of_not_complexPresent
    A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit*t) (rationalPhysicalComplexPhase q) (modeCube K) W D hD hO
  refine ⟨modeCube K,F,W,R,L,m,hFS,hR,hL,fun n hn => (hW n hn).trans ?_,hm,hpass⟩
  exact rationalSharpExteriorWeight_eq_physical a upper h _ _ n

end PeriodicAcoustic.RationalTrigTensor
