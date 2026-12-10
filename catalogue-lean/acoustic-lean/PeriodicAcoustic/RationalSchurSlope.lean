import PeriodicAcoustic.RationalSchurPhysicalNorms
import PeriodicAcoustic.RationalSchurPhysicalEffective

/-! The exact rational slope of the physical mass-normalized Schur trial. -/

open Matrix ContinuousLinearMap UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.RationalTrigTensor

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) {S F : Finset Index} (X : SchurTrial S F)

/-- The dimensionless matrix of the normalized energy slope of the trial Schur operator. -/
def trialSchurSlope : Matrix S S GaussianRat := A.trialSchurMatrix q 1 X - A.trialSchurMatrix q 0 X

set_option maxHeartbeats 1600000 in
/-- Testing the exact slope matrix avoids a separate estimate of the product
of the two trial columns. The phase, trials and exterior chart are fixed. -/
theorem physicalTrialSchurSlope_opNorm_le (hFS : Disjoint F S) (W : ComparableFourierWeight)
    (c : GaussianGramWitness S)
    (h : c.passesUpper (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1) = true) :
    ‖A.physicalTrialEffective q 1 X hFS W - A.physicalTrialEffective q 0 X hFS W‖ ≤
      fourierEnergyUnit * (c.bound : ℝ) := by
  have hc : 0 ≤ c.bound := c.bound_nonneg_of_passesUpper _ _ _ h
  apply opNorm_le_bound _ (mul_nonneg fourierEnergyUnit_pos.le (by exact_mod_cast hc))
  intro v
  have hrows (n : S) :
      ((A.physicalTrialEffective q 1 X hFS W - A.physicalTrialEffective q 0 X hFS W) v) n =
      (fourierEnergyUnit : ℂ) * (GaussianRat.complexMatrix (A.trialSchurSlope q X) *ᵥ v.ofLp) n := by
    change A.physicalTrialEffective q 1 X hFS W v n - A.physicalTrialEffective q 0 X hFS W v n = _
    have h1 := A.physicalTrialSchurRow q 1 X hFS W v n
    have h0 := A.physicalTrialSchurRow q 0 X hFS W v n
    change A.physicalTrialEffective q 1 X hFS W v n = _ at h1
    change A.physicalTrialEffective q 0 X hFS W v n = _ at h0
    have hs : GaussianRat.complexMatrix (A.trialSchurSlope q X) *ᵥ v.ofLp =
        GaussianRat.complexMatrix (A.trialSchurMatrix q 1 X) *ᵥ v.ofLp -
          GaussianRat.complexMatrix (A.trialSchurMatrix q 0 X) *ᵥ v.ofLp := by
      simp [trialSchurSlope,GaussianRat.complexMatrix,Matrix.map_sub,Matrix.sub_mulVec]
    rw [h1,h0,hs,Pi.sub_apply,mul_sub]
  rw [norm_lowRows_eq_scaledWeightedNorm _ _ hrows]
  have hb := c.upper_sound (A.trialSchurSlope q X) (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ => zero_le_one) h v.ofLp
  have hv : ‖v‖ = Inertia.complexWeightedNorm (fun _ : S => 1) v.ofLp := norm_euclidean_eq_complexWeightedNorm_one v
  rw [hv,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb fourierEnergyUnit_pos.le

end PeriodicAcoustic.RationalTrigTensor
