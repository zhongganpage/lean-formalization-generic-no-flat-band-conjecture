import PeriodicAcoustic.EtaRationalSchur
import PeriodicAcoustic.RationalSchurTrialDensity
import PeriodicAcoustic.RationalSchurPhaseSelection
import PeriodicAcoustic.RationalExteriorFloor

/-! Passing finite Gaussian-rational trials at real amplitudes. The chart
is chosen before the rational rectangle, with a fixed rational energy cap. -/

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Inertia.R159
namespace EtaSchurLocalTrial
open ComplexResidual

theorem abs_le_max_abs_of_mem_Icc {l r η : ℝ} (h : η ∈ Icc l r) :
    |η| ≤ max |l| |r| := by
  apply abs_le.mpr
  refine ⟨?_,h.2.trans ((le_abs_self r).trans (le_max_right _ _))⟩
  calc
    -(max |l| |r|) ≤ -|l| := neg_le_neg (le_max_left _ _)
    _ ≤ l := neg_abs_le l
    _ ≤ η := h.1

/-- The uniform ellipticity floor is computed from the endpoints of the
amplitude interval, including when the interval crosses zero. -/
theorem elliptic_of_endpoint_floor {l r a : ℚ} {η : ℝ}
    (ha : a ≤ min (1/50) (1-max |l| |r|)) (hη : η ∈ Icc (l : ℝ) (r : ℝ)) :
    RealElliptic (etaField η) (a : ℝ) := by
  have ha₀ : (a : ℝ) ≤ min (1/50 : ℝ) (1-max |(l : ℝ)| |(r : ℝ)|) := by
    have h : (a : ℝ) ≤ ((min (1/50) (1-max |l| |r|) : ℚ) : ℝ) := Rat.cast_le.mpr ha
    simpa only [Rat.cast_min, Rat.cast_max, Rat.cast_abs, Rat.cast_sub,
      Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using h
  intro x v
  refine (mul_le_mul_of_nonneg_right
    (ha₀.trans (min_le_min_left _ (sub_le_sub_left (abs_le_max_abs_of_mem_Icc hη) 1)))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (etaField_elliptic η x v)

theorem rational_real_phase_eq (q : Fin 3 → ℚ) :
    rationalPhysicalComplexPhase (fun j => QuadraticAlgebra.C (q j)) =
      phaseWithImaginaryPart (normalizedRationalRealPhase q) 0 := by
  rw [RationalTrigTensor.rationalPhysicalComplexPhase_eq_split]
  congr 1
  funext j
  simp [physicalPhase]

theorem not_complexPresent_of_real_omission {η e : ℝ} (q : Fin 3 → ℚ)
    (h : ¬ Present (etaField η) (normalizedRationalRealPhase q) (fourierEnergyUnit*e)) :
    ¬ ComplexPresent (etaField η) (etaField_bounded η) (fourierEnergyUnit*e)
      (rationalPhysicalComplexPhase (fun j => QuadraticAlgebra.C (q j))) := by
  rw [rational_real_phase_eq]
  have hx : phaseWithImaginaryPart (normalizedRationalRealPhase q) 0 =
      fun j => (normalizedRationalRealPhase q j : ℂ) := by
    funext j
    simp [phaseWithImaginaryPart]
  rwa [hx, complexPresent_real_iff]

set_option maxHeartbeats 2000000 in
/-- Choose the retained modes, a fixed sharp exterior chart, and a strictly
passing Gaussian-rational finite trial at an omitted real parameter–energy
point. The coefficient itself is allowed to have irrational amplitude. -/
theorem exists_trial_of_real_omission {η e : ℝ} (q : Fin 3 → ℚ) (a cap : ℚ)
    (ha : 0 < a) (hη : RealElliptic (etaField η) (a : ℝ)) (hcap : e ≤ cap)
    (hO : ¬ Present (etaField η) (normalizedRationalRealPhase q) (fourierEnergyUnit*e)) :
    ∃ (S F : Finset Index) (W : ComparableFourierWeight) (hFS : Disjoint F S)
      (X : RationalTrigTensor.SchurTrial S F) (m : ℝ),
      (∀ n ∉ S, W.weight n =
        fourierEnergyUnit * (rationalSharpExteriorWeight a 0 cap q (fun _ => 0) n : ℝ)) ∧
      (∃ radius bound, rationalExteriorFloorPasses a 0 cap q (fun _ => 0) S radius bound = true) ∧
      0 < m ∧
      MassWeightedPasses (etaField η) (etaField_bounded η) (fourierEnergyUnit*e)
        (phaseWithImaginaryPart (normalizedRationalRealPhase q) 0) S W
        (weightedRightTrialOfRaw W S (X.rawRight hFS))
        (weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS)) m := by
  let k := normalizedRationalRealPhase q
  let H := fourierEnergyUnit * (cap : ℝ)
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨K,hK⟩ := exists_cube_reference_le_sharpWeight har k 0 H
  let S := modeCube K
  have hpos (n : Index) (hn : n ∉ S) : 0 < sharpExteriorFourierWeight (a : ℝ) k 0 H n :=
    (mul_pos (by positivity : 0 < (a : ℝ)/4) (referenceFourierWeight_pos n)).trans_le (hK n hn)
  have hE : fourierEnergyUnit*e ≤ H := mul_le_mul_of_nonneg_left hcap fourierEnergyUnit_pos.le
  have hB : ∀ x, imaginaryPhaseQuadratic (etaField η) 0 x ≤ (0 : ℝ) := by
    intro x
    simp [imaginaryPhaseQuadratic]
  obtain ⟨W,hW,D,hD,_⟩ := exists_sharpWeightedExterior_inverse (etaField η) (etaField_bounded η)
    (etaField_symmetric η) har hη k 0 hB hE S hpos
  have hmiss : ¬ ComplexPresent (etaField η) (etaField_bounded η) (fourierEnergyUnit*e)
      (phaseWithImaginaryPart k 0) := by
    rw [← rational_real_phase_eq q]
    exact not_complexPresent_of_real_omission q hO
  obtain ⟨F,R,L,m,hFS,hR,hL,_,hpass⟩ := exists_finite_raw_massWeighted_passingTrial_of_not_complexPresent
    (etaField η) (etaField_bounded η) (fourierEnergyUnit*e) (phaseWithImaginaryPart k 0) S W D hD hmiss
  obtain ⟨X,m',hm',hpass'⟩ := exists_rationalTrial_of_massWeightedPasses
    (etaField η) (etaField_bounded η) (fourierEnergyUnit*e) (phaseWithImaginaryPart k 0)
    S F hFS W R L hR hL hpass
  have hscale (n : Index) : sharpExteriorFourierWeight (a : ℝ) k 0 H n =
      fourierEnergyUnit * (rationalSharpExteriorWeight a 0 cap q (fun _ => 0) n : ℝ) := by
    simpa only [k, H, normalizedRationalRealPhase, physicalPhase, Rat.cast_zero, mul_zero, Pi.zero_apply, zero_mul] using
      (rationalSharpExteriorWeight_eq_physical a 0 cap q (fun _ => 0) n)
  have hw (n : Index) (hn : n ∉ S) :
      0 < rationalSharpExteriorWeight a 0 cap q (fun _ => 0) n := by
    have hp := hpos n hn
    rw [hscale] at hp
    exact_mod_cast (pos_of_mul_pos_right hp fourierEnergyUnit_pos.le)
  refine ⟨S,F,W,hFS,X,m',fun n hn => (hW n hn).trans (hscale n), ?_,hm',hpass'⟩
  exact exists_rationalExteriorFloorPasses a 0 cap q (fun _ => 0) S ha hw

end EtaSchurLocalTrial
end PeriodicAcoustic.Inertia.R159
