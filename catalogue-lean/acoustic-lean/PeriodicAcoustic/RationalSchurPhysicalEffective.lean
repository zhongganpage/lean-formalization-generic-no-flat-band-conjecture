import PeriodicAcoustic.RationalSchurPhysicalRows
import PeriodicAcoustic.GaussianGramWitness
import PeriodicAcoustic.ScaledTestedNorms

/-! Exact physical coordinates of the effective Gaussian-rational trial
Schur matrix. The only scalar conversion is the original energy unit. -/

noncomputable section

open MeasureTheory UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

namespace RationalTrigTensor

open ComplexResidual

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) (e : ℚ) {S F : Finset Index}
  (X : SchurTrial S F) (hFS : Disjoint F S)

private theorem conjugate_smul_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (r : ℂ) : inner ℂ (r • x) y = conj r * inner ℂ x y := inner_smul_left x y r

private theorem rawLeftAdjoint_single_coeff (n : S) (j : F) :
    finiteFourierCoefficients F ((X.rawLeftAdjoint hFS) (EuclideanSpace.single n (1 : ℂ))).1 j =
      conj (GaussianRat.toComplex (X.left n j)) := by
  rw [X.rawLeftAdjoint_coefficients hFS, PiLp.ofLp_single, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, GaussianRat.complexMatrix, Matrix.map_apply, Matrix.conjTranspose_apply,
    GaussianRat.toComplex_star]

set_option maxHeartbeats 1400000 in
private theorem physicalLeftTrial_on_rightSchurRows (v : EuclideanSpace ℂ S) (n : S) :
    inner ℂ ((X.rawLeftAdjoint hFS) (EuclideanSpace.single n (1 : ℂ))).1
      (A.physicalPencil q e (rawTrialDifference S (X.rawRight hFS) v)) =
    (fourierEnergyUnit : ℂ) * ((GaussianRat.complexMatrix X.left) *ᵥ
      ((GaussianRat.complexMatrix (A.rightSchurResidual q e X F)) *ᵥ v.ofLp)) n := by
  let c := EuclideanSpace.single n (1 : ℂ)
  let g := A.physicalPencil q e (rawTrialDifference S (X.rawRight hFS) v)
  change inner ℂ ((X.rawLeftAdjoint hFS) c).1 g = _
  have hfin := finiteGraphSynthesis_coefficients F (X.rawLeftAdjoint_supported hFS c)
  rw [← hfin, finiteGraphSynthesis, sum_inner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [@conjugate_smul_left (formGraph 0) _ (Submodule.innerProductSpace (formGraph 0)),
    rawLeftAdjoint_single_coeff X hFS n j, Complex.conj_conj]
  have hrow := A.physicalRightSchurRow q e X hFS F v j
  change inner ℂ (fourierGraphMode j.1) g = _ at hrow
  rw [hrow]
  change _ = (fourierEnergyUnit : ℂ) * (GaussianRat.toComplex (X.left n j) *
    ((GaussianRat.complexMatrix (A.rightSchurResidual q e X F)) *ᵥ v.ofLp) j)
  ring

set_option maxHeartbeats 1800000 in
/-- The actual mass-normalized Γ row is the corresponding rational trial
Schur row multiplied by the physical energy unit. The equality is
independent of the chosen exterior weight chart. -/
theorem physicalTrialSchurRow (W : ComparableFourierWeight) (v : EuclideanSpace ℂ S) (n : S) :
    massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField
      (fourierEnergyUnit * (e : ℝ)) (rationalPhysicalComplexPhase q) S W
      (X.rawRight hFS) (X.rawLeftAdjoint hFS) v n =
      (fourierEnergyUnit : ℂ) * ((GaussianRat.complexMatrix (A.trialSchurMatrix q e X)) *ᵥ v.ofLp) n := by
  let g := A.physicalPencil q e (rawTrialDifference S (X.rawRight hFS) v)
  rw [massWeightedTrialEffectiveOfRaw_coord]
  change inner ℂ (fourierGraphMode n.1 - ((X.rawLeftAdjoint hFS) (EuclideanSpace.single n (1 : ℂ))).1) g = _
  rw [inner_sub_left]
  have hright := A.physicalRightSchurRow q e X hFS S v n
  change inner ℂ (fourierGraphMode n.1) g = _ at hright
  have hleft := A.physicalLeftTrial_on_rightSchurRows q e X hFS v n
  change inner ℂ ((X.rawLeftAdjoint hFS) (EuclideanSpace.single n (1 : ℂ))).1 g = _ at hleft
  rw [hright, hleft, A.trialSchurMatrix_mulVec, A.rightSchurResidual_mulVec q e X S]
  simp only [Pi.sub_apply, mul_sub]

/-- The physical trial Schur norm is the dimensionless Euclidean matrix
norm evaluated on the same vector and scaled by the energy unit. -/
theorem physicalTrialSchur_norm (W : ComparableFourierWeight) (v : EuclideanSpace ℂ S) :
    ‖massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField
      (fourierEnergyUnit * (e : ℝ)) (rationalPhysicalComplexPhase q) S W
      (X.rawRight hFS) (X.rawLeftAdjoint hFS) v‖ =
      fourierEnergyUnit * Inertia.complexWeightedNorm (fun _ : S => 1)
        ((GaussianRat.complexMatrix (A.trialSchurMatrix q e X)) *ᵥ v.ofLp) :=
  norm_lowRows_eq_scaledWeightedNorm _ _ (A.physicalTrialSchurRow q e X hFS W v)

/-- A rational Gram witness for the trial matrix gives the lower bound
required by the physical mass-weighted certificate. -/
theorem physicalTrialSchur_lower_of_gram (W : ComparableFourierWeight) (c : GaussianGramWitness S)
    (hcheck : c.passesLower (A.trialSchurMatrix q e X) (fun _ : S => 1) (fun _ : S => 1) = true)
    (v : EuclideanSpace ℂ S) :
    (fourierEnergyUnit * (c.bound : ℝ)) * ‖v‖ ≤
      ‖massWeightedTrialEffectiveOfRaw A.toTrig.field A.toTrig.boundedField
        (fourierEnergyUnit * (e : ℝ)) (rationalPhysicalComplexPhase q) S W
        (X.rawRight hFS) (X.rawLeftAdjoint hFS) v‖ := by
  classical
  have hlower := c.lower_sound (A.trialSchurMatrix q e X) (fun _ : S => 1) (fun _ : S => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) hcheck v.ofLp
  rw [A.physicalTrialSchur_norm q e X hFS W v, norm_euclidean_eq_complexWeightedNorm_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlower fourierEnergyUnit_pos.le

end RationalTrigTensor

end PeriodicAcoustic
