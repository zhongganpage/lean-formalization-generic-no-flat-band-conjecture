import PeriodicAcoustic.Class65MiddleAnnulusRows

/-! The exact lower comparison from the archived annulus. The correction
sums over the common exterior labels with the diagonal reciprocal weight. -/

open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

open Class63 Class59

namespace MiddleWindowRow

def weightedExteriorGram (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) : GaussianRat :=
  ∑ t : LiftRow, ∑ n ∈ boundaryTransverseLabels F,
    QuadraticAlgebra.C ((r.exteriorWeight F n t)⁻¹) *
      rotatedLiftPotential (I.2-n) I.1 t * star (rotatedLiftPotential (J.2-n) J.1 t)

private theorem conj_rat (a : ℚ) : conj (a : ℂ) = (a : ℂ) := by
  rw [← Complex.ofReal_ratCast,Complex.conj_ofReal]

theorem weightedExteriorGram_symm (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : LiftRow × TransverseIndex) :
    (r.weightedExteriorGram F J I).toComplex = conj (r.weightedExteriorGram F I J).toComplex := by
  simp only [weightedExteriorGram,map_sum,map_mul,GaussianRat.toComplex_real,GaussianRat.toComplex_star,
    conj_rat,Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

def coreDiagonalCorrection (r : MiddleWindowRow) (I : LiftRow × TransverseIndex) : ℚ :=
  rotatedLiftFreeSign I.1 *
    ((200*r.kineticNumerator I.2-r.midpointNumerator : ℤ) : ℚ)/12800-
    (r.radiusNumerator : ℚ)/12800

abbrev AnnulusCoreIndex (F : Finset TransverseIndex) := LiftRow × F

def annulusLowerEntry (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (I J : AnnulusCoreIndex F) : GaussianRat :=
  let u : LiftRow × TransverseIndex := (I.1,I.2)
  let v : LiftRow × TransverseIndex := (J.1,J.2)
  rotatedLiftPotential (u.2-v.2) u.1 v.1 +
    (if I = J then QuadraticAlgebra.C (r.coreDiagonalCorrection u) else 0) -
    r.weightedExteriorGram F u v

noncomputable def annulusLowerMatrix (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    Matrix (AnnulusCoreIndex F) (AnnulusCoreIndex F) ℂ :=
  GaussianRat.complexMatrix (r.annulusLowerEntry F)

theorem annulusLowerMatrix_isHermitian (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    (r.annulusLowerMatrix F).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro I J
  change conj (r.annulusLowerEntry F J I).toComplex = (r.annulusLowerEntry F I J).toComplex
  simp only [annulusLowerEntry,map_add,map_sub]
  rw [weightedExteriorGram_symm r F (I.1,I.2.val) (J.1,J.2.val),Complex.conj_conj]
  have hSwap : (J.2.val-I.2.val : TransverseIndex) = -(I.2.val-J.2.val) := by abel
  rw [hSwap,rotatedLiftPotential_neg,Complex.conj_conj]
  by_cases h : I = J
  · subst J
    simp
  · simp [h,Ne.symm h]

end MiddleWindowRow
end PeriodicAcoustic.Class65
