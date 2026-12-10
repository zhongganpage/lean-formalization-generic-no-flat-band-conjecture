import PeriodicAcoustic.RationalSchurSlope

/-! The exact energy slope is minus the mass pairing of the two finite trials. -/

noncomputable section

open Matrix ContinuousLinearMap UnitAddTorus
open scoped Matrix

namespace PeriodicAcoustic.RationalTrigTensor

variable (A : RationalTrigTensor) (q : Fin 3 → GaussianRat) {S F : Finset Index}

/-- The unit change of normalized energy subtracts the identity from any
square pencil block indexed by the same set of Fourier modes. -/
theorem pencilMatrix_one_eq_zero_sub_identity (G : Finset Index) :
    A.pencilMatrix q 1 G G = A.pencilMatrix q 0 G G - 1 := by
  apply Matrix.ext
  intro n m
  by_cases h : n = m
  · subst m
    simp [pencilMatrix, pencilEntry]
  · have hnm : n.1 ≠ m.1 := fun hh => h (Subtype.ext hh)
    simp [pencilMatrix, pencilEntry, h, hnm]

/-- A pencil block between disjoint Fourier index sets is independent of energy. -/
theorem pencilMatrix_eq_of_disjoint (h : Disjoint S F) (e e' : ℚ) :
    A.pencilMatrix q e S F = A.pencilMatrix q e' S F := by
  apply Matrix.ext
  intro n m
  have hnm : n.1 ≠ m.1 := fun hh => (Finset.disjoint_left.mp h) n.2 (hh.symm ▸ m.2)
  simp [pencilMatrix, pencilEntry, hnm]

/-- The trial slope depends only on the left and right trial matrices.
It is the negative pairing of their retained and exterior components. -/
theorem trialSchurSlope_eq_neg_mass (X : SchurTrial S F) (hFS : Disjoint F S) :
    A.trialSchurSlope q X = -1 - X.left * X.right := by
  unfold trialSchurSlope trialSchurMatrix rightSchurResidual
  rw [A.pencilMatrix_one_eq_zero_sub_identity q S, A.pencilMatrix_one_eq_zero_sub_identity q F,
    A.pencilMatrix_eq_of_disjoint q hFS.symm 1 0, A.pencilMatrix_eq_of_disjoint q hFS 1 0]
  simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]
  abel

/-- The product of the left and right trials on the retained Fourier coordinates. -/
def SchurTrial.trialMassProduct (X : SchurTrial S F) : EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  (Matrix.toEuclideanLin (GaussianRat.complexMatrix (X.left * X.right))).toContinuousLinearMap

set_option maxHeartbeats 1800000 in
/-- The real normalized energy step scales the finite mass pairing by the
physical energy unit. The result is independent of the exterior weight chart. -/
theorem physicalTrialSchurSlope_eq_neg_mass (X : SchurTrial S F) (hFS : Disjoint F S)
    (W : ComparableFourierWeight) :
    A.physicalTrialEffective q 1 X hFS W - A.physicalTrialEffective q 0 X hFS W =
      (fourierEnergyUnit : ℂ) • (-(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ S)) - X.trialMassProduct) := by
  have hM : GaussianRat.complexMatrix (A.trialSchurSlope q X) =
      -(1 : Matrix S S ℂ) - GaussianRat.complexMatrix (X.left * X.right) := by
    rw [A.trialSchurSlope_eq_neg_mass q X hFS]
    simp [GaussianRat.complexMatrix, Matrix.map_sub, Matrix.map_neg, Matrix.map_one]
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro n
  change A.physicalTrialEffective q 1 X hFS W v n - A.physicalTrialEffective q 0 X hFS W v n =
    (fourierEnergyUnit : ℂ) * (-(v n) - X.trialMassProduct v n)
  have h1 := A.physicalTrialSchurRow q 1 X hFS W v n
  have h0 := A.physicalTrialSchurRow q 0 X hFS W v n
  change A.physicalTrialEffective q 1 X hFS W v n = _ at h1
  change A.physicalTrialEffective q 0 X hFS W v n = _ at h0
  have hs : GaussianRat.complexMatrix (A.trialSchurSlope q X) *ᵥ v.ofLp =
      GaussianRat.complexMatrix (A.trialSchurMatrix q 1 X) *ᵥ v.ofLp -
        GaussianRat.complexMatrix (A.trialSchurMatrix q 0 X) *ᵥ v.ofLp := by
    simp [trialSchurSlope, GaussianRat.complexMatrix, Matrix.map_sub, Matrix.sub_mulVec]
  rw [h1, h0, ← mul_sub, ← Pi.sub_apply, ← hs, hM, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
  rfl

set_option maxHeartbeats 1000000 in
/-- An upper bound on the physical trial slope using just the mass product. -/
theorem physicalTrialSchurSlope_opNorm_le_one_add_mass (X : SchurTrial S F) (hFS : Disjoint F S)
    (W : ComparableFourierWeight) :
    ‖A.physicalTrialEffective q 1 X hFS W - A.physicalTrialEffective q 0 X hFS W‖ ≤
      fourierEnergyUnit * (1 + ‖X.trialMassProduct‖) := by
  rw [A.physicalTrialSchurSlope_eq_neg_mass q X hFS W, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg fourierEnergyUnit_pos.le]
  apply mul_le_mul_of_nonneg_left _ fourierEnergyUnit_pos.le
  calc
    _ ≤ ‖-(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ S))‖ + ‖X.trialMassProduct‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_neg]
      have hid : ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ S)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact add_le_add hid le_rfl

end PeriodicAcoustic.RationalTrigTensor
