import PeriodicAcoustic.RationalSchurIntervalCompleteness
import PeriodicAcoustic.RationalSchurIntervalExample

/-! Executable exact arithmetic for the closed-interval certificate. -/

open Set Matrix
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

/-- Check the disjoint supports, the exterior floor, the four endpoint
bounds, the midpoint bound, the slope bound, and the strict margin. -/
def schurIntervalCheck (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (a upper lo hi : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S) : Bool :=
  let w (n : A.schurExteriorRows S F) :=
    (rationalSharpExteriorWeight a upper hi (fun j => (q j).re) (fun j => (q j).im) n.1)⁻¹
  decide (Disjoint F S ∧ lo ≤ hi) &&
    rationalExteriorFloorPasses a upper hi (fun j => (q j).re) (fun j => (q j).im)
      S c.cubeRadius c.phaseBound &&
    c.leftLo.passesUpper (A.leftSchurResidual q lo X (A.schurExteriorRows S F))ᴴ (fun _ => 1) w &&
    c.leftHi.passesUpper (A.leftSchurResidual q hi X (A.schurExteriorRows S F))ᴴ (fun _ => 1) w &&
    c.rightLo.passesUpper (A.rightSchurResidual q lo X (A.schurExteriorRows S F)) (fun _ => 1) w &&
    c.rightHi.passesUpper (A.rightSchurResidual q hi X (A.schurExteriorRows S F)) (fun _ => 1) w &&
    c.midpoint.passesLower (A.trialSchurMatrix q ((lo+hi)/2) X) (fun _ => 1) (fun _ => 1) &&
    c.slope.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) &&
    decide (max c.leftLo.bound c.leftHi.bound * max c.rightLo.bound c.rightHi.bound <
      c.midpoint.bound - ((hi-lo)/2) * c.slope.bound)

theorem schurIntervalCheck_iff (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (a upper lo hi : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S) :
    A.schurIntervalCheck q a upper lo hi X c = true ↔ Disjoint F S ∧ A.SchurIntervalPasses q a upper lo hi X c := by
  simp only [schurIntervalCheck, SchurIntervalPasses, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem noFlatOn_of_schurIntervalCheck (A : RationalTrigTensor) (q : Fin 3 → GaussianRat)
    (a upper lo hi : ℚ) {S F : Finset Index} (X : SchurTrial S F) (c : SchurIntervalWitness S)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (h : A.schurIntervalCheck q a upper lo hi X c = true) :
    NoFlatOn A.toTrig.field (Icc (fourierEnergyUnit*(lo : ℝ)) (fourierEnergyUnit*(hi : ℝ))) := by
  obtain ⟨hFS,hpass⟩ := (A.schurIntervalCheck_iff q a upper lo hi X c).mp h
  exact A.noFlatOn_of_schurIntervalPasses q a upper lo hi X c hFS hell hupper hpass

theorem CertifiedSchurInterval.check_eq_true {A : RationalTrigTensor} {a upper : ℚ}
    (c : CertifiedSchurInterval A a upper) :
    A.schurIntervalCheck c.phase a upper c.lo c.hi c.trial c.witness = true :=
  (A.schurIntervalCheck_iff c.phase a upper c.lo c.hi c.trial c.witness).mpr ⟨c.disjoint,c.passes⟩

end PeriodicAcoustic.RationalTrigTensor

namespace PeriodicAcoustic.RationalSchurPointExample

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
theorem interval_check_passes :
    tensor.schurIntervalCheck zeroPhase (4/5) (6/5) (2/5) (3/5) trial intervalWitness = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem reversed_interval_check_fails :
    tensor.schurIntervalCheck zeroPhase (4/5) (6/5) (3/5) (2/5) trial intervalWitness = false := by
  decide +kernel

end PeriodicAcoustic.RationalSchurPointExample
