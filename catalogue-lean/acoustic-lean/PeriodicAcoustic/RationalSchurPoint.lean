import PeriodicAcoustic.RationalSchurPhysicalNorms
import PeriodicAcoustic.RationalSchurPhysicalEffective
import PeriodicAcoustic.RationalExteriorFloor

/-! A finite, exact rational certificate for omission at a normalized energy. -/

open Matrix UnitAddTorus
open scoped Matrix BigOperators

namespace PeriodicAcoustic.RationalTrigTensor

/-- One finite exterior floor check and three Gaussian-rational Gram witnesses. -/
structure SchurPointWitness (S : Finset Index) where
  cubeRadius : ℕ
  phaseBound : ℚ
  right : GaussianGramWitness S
  left : GaussianGramWitness S
  effective : GaussianGramWitness S

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (a upper h e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (c : SchurPointWitness S)

/-- The numerical checks consist of rational matrix products, positivity
of finitely many numbers, and one strict rational margin. -/
def schurPointPasses : Bool :=
  let k j := (q j).re
  let b j := (q j).im
  let w (n : A.schurExteriorRows S F) := (rationalSharpExteriorWeight a upper h k b n.1)⁻¹
  rationalExteriorFloorPasses a upper h k b S c.cubeRadius c.phaseBound &&
    (decide (e ≤ h ∧ c.left.bound * c.right.bound < c.effective.bound) &&
      (c.right.passesUpper (A.rightSchurResidual q e X (A.schurExteriorRows S F)) (fun _ => 1) w &&
        (c.left.passesUpper (A.leftSchurResidual q e X (A.schurExteriorRows S F))ᴴ (fun _ => 1) w &&
          c.effective.passesLower (A.trialSchurMatrix q e X) (fun _ => 1) (fun _ => 1))))

theorem rationalPhysicalComplexPhase_eq_split (q : Fin 3 → GaussianRat) :
    rationalPhysicalComplexPhase q =
      phaseWithImaginaryPart (physicalPhase (fun j => ((q j).re : ℝ)))
        (physicalPhase (fun j => ((q j).im : ℝ))) := by
  funext j
  apply Complex.ext <;> simp [rationalPhysicalComplexPhase, phaseWithImaginaryPart, physicalPhase,
    GaussianRat.toComplex_eq, Complex.mul_re, Complex.mul_im]

private theorem opNorm_nonnegative {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : U →L[ℂ] V) : 0 ≤ ‖T‖ := T.opNorm_nonneg

set_option maxHeartbeats 2200000 in
/-- Passing the finite rational certificate excludes the stated physical
complex fibre. -/
theorem not_complexPresent_of_schurPointPasses (hFS : Disjoint F S)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hpass : A.schurPointPasses q a upper h e X c = true) :
    ¬ ComplexPresent A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ)) (rationalPhysicalComplexPhase q) := by
  let k j := (q j).re
  let b j := (q j).im
  let kr := physicalPhase (fun j => (k j : ℝ))
  let bi := physicalPhase (fun j => (b j : ℝ))
  let B := (upper : ℝ) * ∑ j, (bi j)^2
  let w (n : Index) := rationalSharpExteriorWeight a upper h k b n
  simp only [schurPointPasses,Bool.and_eq_true,decide_eq_true_eq] at hpass
  obtain ⟨hfloor, ⟨he,hm⟩, hR, hL, hΓ⟩ := hpass
  obtain ⟨ha, hw⟩ := rationalExteriorFloorPasses_sound a upper h k b S c.cubeRadius c.phaseBound hfloor
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hWscale (n : Index) : sharpExteriorFourierWeight (a : ℝ) kr B (fourierEnergyUnit * (h : ℝ)) n =
      fourierEnergyUnit * (w n : ℝ) := rationalSharpExteriorWeight_eq_physical a upper h k b n
  obtain ⟨W, hW⟩ := exists_comparable_sharpExteriorWeight har kr B (fourierEnergyUnit * (h : ℝ)) S (by
    intro n hn
    rw [hWscale]
    exact mul_pos fourierEnergyUnit_pos (by exact_mod_cast hw n hn))
  have hw' (n : A.schurExteriorRows S F) : 0 < w n.1 := hw n.1 (Finset.mem_sdiff.mp n.2).2
  have hW' (n : A.schurExteriorRows S F) : W.weight n.1 = fourierEnergyUnit * (w n.1 : ℝ) :=
    (hW n.1 (Finset.mem_sdiff.mp n.2).2).trans (hWscale _)
  have hhE : fourierEnergyUnit * (e : ℝ) ≤ fourierEnergyUnit * (h : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast he) fourierEnergyUnit_pos.le
  obtain ⟨D, hD, hInv⟩ := weightedExteriorCompression_inverse_bound W A.toTrig.field A.toTrig.boundedField
    A.toTrig.field_symmetric hell kr bi (imaginaryPhaseQuadratic_le_of_upper _ bi hupper) hhE S hW
  have hphase : phaseWithImaginaryPart kr bi = rationalPhysicalComplexPhase q :=
    (rationalPhysicalComplexPhase_eq_split q).symm
  rw [hphase] at hD
  apply ComplexResidual.not_complexPresent_of_massWeightedResidual A.toTrig.field A.toTrig.boundedField
    _ (rationalPhysicalComplexPhase q) S W D hD hInv
    (ComplexResidual.weightedRightTrialOfRaw W S (X.rawRight hFS))
    (ComplexResidual.weightedLeftTrialOfRaw W S (X.rawLeftAdjoint hFS))
    (m := fourierEnergyUnit * (c.effective.bound : ℝ))
  change (∀ v, (fourierEnergyUnit * (c.effective.bound : ℝ)) * ‖v‖ ≤ ‖A.physicalTrialEffective q e X hFS W v‖) ∧
    ‖A.physicalLeftResidual q e X hFS W‖ * ‖A.physicalRightResidual q e X hFS W‖ <
      fourierEnergyUnit * (c.effective.bound : ℝ)
  refine ⟨A.physicalTrialSchur_lower_of_gram q e X hFS W c.effective hΓ, ?_⟩
  have hLeft := A.physicalLeftResidual_opNorm_le q e X hFS W (fun n => w n.1) hw' hW' c.left hL
  have hRight := A.physicalRightResidual_opNorm_le q e X hFS W (fun n => w n.1) hw' hW' c.right hR
  let C := fourierEnergyUnit
  have hLeftSign := c.left.bound_nonneg_of_passesUpper _ _ _ hL
  have hLeftBound : 0 ≤ Real.sqrt C * (c.left.bound : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hLeftSign)
  have hRightNonneg := @opNorm_nonnegative (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _
    (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace (A.physicalRightResidual q e X hFS W)
  have hMargin : (c.left.bound : ℝ) * (c.right.bound : ℝ) < (c.effective.bound : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ (Real.sqrt C * (c.left.bound : ℝ)) * (Real.sqrt C * (c.right.bound : ℝ)) :=
      mul_le_mul hLeft hRight hRightNonneg hLeftBound
    _ = (Real.sqrt C)^2 * ((c.left.bound : ℝ) * (c.right.bound : ℝ)) := by ring
    _ = C * ((c.left.bound : ℝ) * (c.right.bound : ℝ)) := by rw [Real.sq_sqrt fourierEnergyUnit_pos.le]
    _ < _ := mul_lt_mul_of_pos_left hMargin fourierEnergyUnit_pos

/-- Passing the check at one fixed complex phase excludes a flat band
at the corresponding physical energy. -/
theorem not_flat_of_schurPointPasses (hFS : Disjoint F S)
    (hell : RealElliptic A.toTrig.field (a : ℝ))
    (hupper : ∀ x (v : Phase), ∑ i, ∑ j, A.toTrig.field x i j * (v i * v j) ≤ (upper : ℝ) * (∑ i, v i^2))
    (hpass : A.schurPointPasses q a upper h e X c = true) : ¬ Flat A.toTrig.field (fourierEnergyUnit * (e : ℝ)) := by
  have hfloor : rationalExteriorFloorPasses a upper h (fun j => (q j).re) (fun j => (q j).im)
      S c.cubeRadius c.phaseBound = true := by
    have hp := hpass
    simp only [schurPointPasses, Bool.and_eq_true] at hp
    exact hp.1
  have ha : 0 < a := (rationalExteriorFloorPasses_sound _ _ _ _ _ _ _ _ hfloor).1
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  intro hflat
  exact A.not_complexPresent_of_schurPointPasses q a upper h e X c hFS hell hupper hpass
    ((flat_iff_complex_persistence A.toTrig.field A.toTrig.boundedField (a : ℝ) har hell _).mp hflat
      (rationalPhysicalComplexPhase q))

end PeriodicAcoustic.RationalTrigTensor
