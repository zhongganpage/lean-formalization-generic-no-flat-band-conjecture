import PeriodicAcoustic.Class65MiddleAnnulusComparison

/-! Exact weighted boundary Gram on the finite interface of a source
annulus and its quadratic form in the reciprocal exterior weights. -/

noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class65

open Class63 Class59 MiddleWindowRow

abbrev AnnulusBoundaryIndex (F : Finset TransverseIndex) :=
  LiftRow × boundaryTransverseLabels F

def annulusBoundaryMatrix (F : Finset TransverseIndex) :
    Matrix (AnnulusCoreIndex F) (AnnulusBoundaryIndex F) ℂ :=
  fun a b => (rotatedLiftPotential (a.2.val-b.2.val) a.1 b.1).toComplex

def annulusBoundaryInverseWeight (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (b : AnnulusBoundaryIndex F) : ℝ := ((r.exteriorWeight F b.2.val b.1 : ℝ))⁻¹

def annulusExteriorWeightedGram (r : MiddleWindowRow) (F : Finset TransverseIndex) :
    Matrix (AnnulusCoreIndex F) (AnnulusCoreIndex F) ℂ :=
  annulusBoundaryMatrix F *
    Matrix.diagonal (fun b => (annulusBoundaryInverseWeight r F b : ℂ)) *
    (annulusBoundaryMatrix F)ᴴ

theorem annulusExteriorWeightedGram_apply (r : MiddleWindowRow) (F : Finset TransverseIndex)
    (a b : AnnulusCoreIndex F) :
    annulusExteriorWeightedGram r F a b =
      (r.weightedExteriorGram F (a.1,a.2.val) (b.1,b.2.val)).toComplex := by
  classical
  rw [annulusExteriorWeightedGram,Matrix.mul_apply,Fintype.sum_prod_type,weightedExteriorGram,map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_sum]
  let B := boundaryTransverseLabels F
  let u (n : TransverseIndex) := rotatedLiftPotential (a.2.val-n) a.1 t
  let v (n : TransverseIndex) := rotatedLiftPotential (b.2.val-n) b.1 t
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,annulusBoundaryMatrix,
    annulusBoundaryInverseWeight]
  change (∑ n : {m // m ∈ B},
    (u n.val).toComplex * (((r.exteriorWeight F n.val t : ℝ)⁻¹ : ℝ) : ℂ) *
      star (v n.val).toComplex) =
      ∑ n ∈ B, GaussianRat.toComplex (QuadraticAlgebra.C ((r.exteriorWeight F n t)⁻¹)*u n*star (v n))
  rw [← Finset.sum_attach B (fun n =>
    GaussianRat.toComplex (QuadraticAlgebra.C ((r.exteriorWeight F n t)⁻¹)*u n*star (v n)))]
  have hAttach : (Finset.univ : Finset {m // m ∈ B}) = B.attach := by ext k; simp
  rw [hAttach]
  apply Finset.sum_congr rfl
  intro n _
  simp only [map_mul,GaussianRat.toComplex_real,GaussianRat.toComplex_star,
    Complex.ofReal_inv,Complex.ofReal_ratCast,Rat.cast_inv,Complex.star_def]
  ring

theorem reciprocalGram_quadratic_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (C : Matrix I J ℂ) (w : J → ℝ) (x : I → ℂ) :
    (star x ⬝ᵥ (C*Matrix.diagonal (fun j => (w j : ℂ))*Cᴴ) *ᵥ x).re =
      ∑ j, w j*‖(Cᴴ *ᵥ x) j‖^2 := by
  have hAdj : star x ᵥ* C = star (Cᴴ *ᵥ x) := by
    calc
      _ = star x ᵥ* (Cᴴ)ᴴ := by rw [Matrix.conjTranspose_conjTranspose]
      _ = _ := by rw [vecMul_conjTranspose,star_star]
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,hAdj]
  simp only [dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,Complex.star_def,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  let z := (Cᴴ *ᵥ x) j
  change (conj z*((w j : ℂ)*z)).re = _
  rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.normSq_eq_norm_sq,z]

theorem annulusExteriorWeightedGram_quadratic (r : MiddleWindowRow)
    (F : Finset TransverseIndex) (x : AnnulusCoreIndex F → ℂ) :
    (star x ⬝ᵥ (annulusExteriorWeightedGram r F *ᵥ x)).re =
      ∑ j, annulusBoundaryInverseWeight r F j*‖((annulusBoundaryMatrix F)ᴴ *ᵥ x) j‖^2 :=
  reciprocalGram_quadratic_eq _ _ _

end PeriodicAcoustic.Class65
