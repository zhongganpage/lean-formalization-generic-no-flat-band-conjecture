import PeriodicAcoustic.RationalSchurPhysicalRows
import PeriodicAcoustic.ScaledTestedNorms
import PeriodicAcoustic.GaussianGramWitness

/-! Exact residual norms and the finite rational bounds on the physical operator norms. -/

open MeasureTheory UnitAddTorus Matrix ContinuousLinearMap
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic.RationalTrigTensor

open ComplexResidual

attribute [local instance] circleHaarMeasureSpace

/-- The finite bandwidth of the pencil on retained modes and trial columns. -/
def schurBandwidth (A : RationalTrigTensor) (S F : Finset Index) : Finset Index :=
  (S ∪ F).biUnion fun n => insert n ((A.frequencies.image (fun g => g + n)) ∪ (A.frequencies.image (fun g => -g + n)))

/-- The resulting exterior residual rows. -/
def schurExteriorRows (A : RationalTrigTensor) (S F : Finset Index) : Finset Index :=
  A.schurBandwidth S F \ S

noncomputable section

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S) (W : ComparableFourierWeight)

abbrev physicalRightResidual : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  massWeightedRightResidualOfRaw A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
    (rationalPhysicalComplexPhase q) S W (X.rawRight hFS)

abbrev physicalLeftResidual : exteriorGraph 0 S →L[ℂ] EuclideanSpace ℂ S :=
  massWeightedLeftResidualOfRaw A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
    (rationalPhysicalComplexPhase q) S W (X.rawLeftAdjoint hFS)

abbrev physicalLeftAdjointResidual : EuclideanSpace ℂ S →L[ℂ] exteriorGraph 0 S :=
  adjoint (𝕜 := ℂ) (E := exteriorGraph 0 S) (F := EuclideanSpace ℂ S) (A.physicalLeftResidual q e X hFS W)

abbrev physicalTrialEffective : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField (fourierEnergyUnit * (e : ℝ))
    (rationalPhysicalComplexPhase q) S W (X.rawRight hFS) (X.rawLeftAdjoint hFS)

variable (w : A.schurExteriorRows S F → ℚ) (hw : ∀ n, 0 < w n)
  (hW : ∀ n, W.weight n.1 = fourierEnergyUnit * (w n : ℝ))

private theorem xy_opNorm_le_bound {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : U →L[ℂ] V) {r : ℝ} (hr : 0 ≤ r) (h : ∀ v, ‖T v‖ ≤ r * ‖v‖) : ‖T‖ ≤ r :=
  opNorm_le_bound T hr h

include hw hW

set_option maxHeartbeats 1600000 in
/-- The right operator residual has exactly the finite reciprocal-weighted row norm. -/
theorem physicalRightResidual_norm (v : EuclideanSpace ℂ S) :
    ‖A.physicalRightResidual q e X hFS W v‖ = Real.sqrt fourierEnergyUnit * Inertia.complexWeightedNorm
      (fun n => (w n)⁻¹) (GaussianRat.complexMatrix (A.rightSchurResidual q e X (A.schurExteriorRows S F)) *ᵥ v.ofLp) := by
  let u := rawTrialDifference S (X.rawRight hFS) v
  have hu : FourierGraphSupported (S ∪ F) u := rawTrialDifference_supported _ _ (X.rawRight_supported hFS v)
  have hs : FourierGraphSupported (A.schurBandwidth S F) (A.physicalPencil q e u) :=
    A.toTrig.complexFormPencil_fourierSupported _ _ _ _ hu
  have hh : A.physicalRightResidual q e X hFS W v = W.exteriorTestVector S (A.physicalPencil q e u) := by
    unfold physicalRightResidual
    rw [massWeightedRightResidualOfRaw_eq]
    rfl
  rw [hh]
  exact W.exteriorTestVector_norm_eq_scaledWeightedNorm S (A.schurBandwidth S F) _ hs w hw hW _
    (A.physicalRightSchurRow q e X hFS (A.schurExteriorRows S F) v)

set_option maxHeartbeats 1600000 in
/-- The left operator residual is measured through its adjoint, with the same row weights. -/
theorem physicalLeftAdjointResidual_norm (v : EuclideanSpace ℂ S) :
    ‖A.physicalLeftAdjointResidual q e X hFS W v‖ = Real.sqrt fourierEnergyUnit * Inertia.complexWeightedNorm
      (fun n => (w n)⁻¹) (GaussianRat.complexMatrix (A.leftSchurResidual q e X (A.schurExteriorRows S F))ᴴ *ᵥ v.ofLp) := by
  let u := rawTrialDifference S (X.rawLeftAdjoint hFS) v
  have hu : FourierGraphSupported (S ∪ F) u := rawTrialDifference_supported _ _ (X.rawLeftAdjoint_supported hFS v)
  have hs : FourierGraphSupported (A.schurBandwidth S F) ((A.physicalPencil q e).adjoint u) :=
    A.toTrig.complexFormPencil_adjoint_fourierSupported _ _ _ _ hu
  have hh : A.physicalLeftAdjointResidual q e X hFS W v =
      W.exteriorTestVector S ((A.physicalPencil q e).adjoint u) := by
    unfold physicalLeftAdjointResidual physicalLeftResidual
    rw [massWeightedLeftResidualOfRaw_adjoint_eq]
    rfl
  rw [hh]
  exact W.exteriorTestVector_norm_eq_scaledWeightedNorm S (A.schurBandwidth S F) _ hs w hw hW _
    (A.physicalLeftAdjointSchurRow q e X hFS (A.schurExteriorRows S F) v)

set_option maxHeartbeats 1600000 in
/-- A rational upper Gram witness bounds the physical right residual operator. -/
theorem physicalRightResidual_opNorm_le (c : GaussianGramWitness S)
    (h : c.passesUpper (A.rightSchurResidual q e X (A.schurExteriorRows S F)) (fun _ => 1) (fun n => (w n)⁻¹) = true) :
    ‖A.physicalRightResidual q e X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (c.bound : ℝ) := by
  have hc := c.bound_nonneg_of_passesUpper _ _ _ h
  have hcr : 0 ≤ (c.bound : ℝ) := by exact_mod_cast hc
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  apply @xy_opNorm_le_bound (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne (A.physicalRightResidual q e X hFS W)
    _ (mul_nonneg (Real.sqrt_nonneg _) hcr)
  intro v
  have hv : ‖v‖ = Inertia.complexWeightedNorm (fun _ : S => 1) v.ofLp := norm_euclidean_eq_complexWeightedNorm_one v
  calc
    _ = _ := A.physicalRightResidual_norm q e X hFS W w hw hW v
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.upper_sound _ _ _ (fun _ => zero_le_one)
      (fun n => (inv_pos.mpr (hw n)).le) h v.ofLp) (Real.sqrt_nonneg _)
    _ = _ := by rw [← hv, mul_assoc]

set_option maxHeartbeats 1600000 in
/-- A rational upper Gram witness for the adjoint rows bounds the physical left operator. -/
theorem physicalLeftResidual_opNorm_le (c : GaussianGramWitness S)
    (h : c.passesUpper (A.leftSchurResidual q e X (A.schurExteriorRows S F))ᴴ (fun _ => 1)
      (fun n => (w n)⁻¹) = true) :
    ‖A.physicalLeftResidual q e X hFS W‖ ≤ Real.sqrt fourierEnergyUnit * (c.bound : ℝ) := by
  have he : ‖A.physicalLeftAdjointResidual q e X hFS W‖ = ‖A.physicalLeftResidual q e X hFS W‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [← he]
  have hc := c.bound_nonneg_of_passesUpper _ _ _ h
  have hcr : 0 ≤ (c.bound : ℝ) := by exact_mod_cast hc
  let ne := (Submodule.innerProductSpace (exteriorGraph 0 S)).toNormedSpace
  apply @xy_opNorm_le_bound (EuclideanSpace ℂ S) (exteriorGraph 0 S) _ _ _ ne (A.physicalLeftAdjointResidual q e X hFS W)
    _ (mul_nonneg (Real.sqrt_nonneg _) hcr)
  intro v
  have hv : ‖v‖ = Inertia.complexWeightedNorm (fun _ : S => 1) v.ofLp := norm_euclidean_eq_complexWeightedNorm_one v
  calc
    _ = _ := A.physicalLeftAdjointResidual_norm q e X hFS W w hw hW v
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.upper_sound _ _ _ (fun _ => zero_le_one)
      (fun n => (inv_pos.mpr (hw n)).le) h v.ofLp) (Real.sqrt_nonneg _)
    _ = _ := by rw [← hv, mul_assoc]

end

end PeriodicAcoustic.RationalTrigTensor
