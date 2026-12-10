import PeriodicAcoustic.ResidualPolynomialTest
import PeriodicAcoustic.ResidualPolynomialMoments
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.MvPolynomial

/-! Hermitian Gram matrices for phase polynomial residuals. Entries are
finite coefficient sums with the exact rational monomial moments. -/

noncomputable section

open Set MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

namespace PeriodicAcoustic
namespace PhasePolynomialGram

def average (p : ResidualPhasePolynomial) : ℂ :=
  PhasePolynomialMoment.weightedCoefficientSum p

theorem integral_eval (p : ResidualPhasePolynomial) :
    (∫ q in residualPhaseCube, phasePolynomialEval q p) = average p := by
  simpa [residualPhaseCube, phasePolynomialEval, average, MvPolynomial.eval₂_id] using
    PhasePolynomialMoment.integral_eval₂_eq_map_weightedCoefficientSum (RingHom.id ℂ) p

theorem continuous_eval (p : ResidualPhasePolynomial) : Continuous (fun q => phasePolynomialEval q p) :=
  p.continuous_eval.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

theorem integrableOn_eval (p : ResidualPhasePolynomial) :
    IntegrableOn (fun q => phasePolynomialEval q p) residualPhaseCube :=
  (continuous_eval p).continuousOn.integrableOn_compact residualPhaseCube_isCompact

theorem average_sum {ι : Type*} (S : Finset ι) (p : ι → ResidualPhasePolynomial) :
    average (∑ i ∈ S, p i) = ∑ i ∈ S, average (p i) := by
  simp only [← integral_eval, phasePolynomialEval, map_sum]
  exact integral_finsetSum S (fun i _ => integrableOn_eval (p i))

theorem average_C_mul (c : ℂ) (p : ResidualPhasePolynomial) :
    average (MvPolynomial.C c * p) = c*average p := by
  simp only [← integral_eval, phasePolynomialEval, map_mul, MvPolynomial.eval_C, integral_const_mul]

theorem average_mul_C (p : ResidualPhasePolynomial) (c : ℂ) :
    average (p * MvPolynomial.C c) = average p*c := by
  rw [mul_comm, average_C_mul, mul_comm]

/-- Conjugate the coefficients, keeping the phase variables real. -/
def conjugate (p : ResidualPhasePolynomial) : ResidualPhasePolynomial :=
  MvPolynomial.map (starRingEnd ℂ) p

theorem eval_conjugate (p : ResidualPhasePolynomial) (q : Phase) :
    phasePolynomialEval q (conjugate p) = conj (phasePolynomialEval q p) := by
  rw [phasePolynomialEval, conjugate, MvPolynomial.eval_map]
  have hc : (fun i => (q i : ℂ)) = (starRingEnd ℂ) ∘ fun i => (q i : ℂ) := by
    funext i
    simp
  rw [congrArg (fun g => MvPolynomial.eval₂ (starRingEnd ℂ) g p) hc,
    ← MvPolynomial.eval₂_comp]
  rfl

theorem average_conjugate (p : ResidualPhasePolynomial) : average (conjugate p) = conj (average p) := by
  simp only [← integral_eval, eval_conjugate, integral_conj]

theorem conjugate_mul (p q : ResidualPhasePolynomial) :
    conjugate (p*q) = conjugate p*conjugate q := map_mul _ _ _

theorem conjugate_involutive (p : ResidualPhasePolynomial) : conjugate (conjugate p) = p := by
  unfold conjugate
  rw [MvPolynomial.map_map]
  have h : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext x; simp
  rw [h,MvPolynomial.map_id]

def linearCombination {ι : Type*} [Fintype ι] (x : ι → ℂ) (p : ι → ResidualPhasePolynomial) :
    ResidualPhasePolynomial :=
  ∑ i, MvPolynomial.C (x i) * p i

def matrix {ι : Type*} (p : ι → ResidualPhasePolynomial) : Matrix ι ι ℂ :=
  Matrix.of fun i j => average (conjugate (p i) * p j)

theorem matrix_isHermitian {ι : Type*} (p : ι → ResidualPhasePolynomial) :
    (matrix p).IsHermitian := by
  ext i j
  change conj (average (conjugate (p j) * p i)) = average (conjugate (p i) * p j)
  rw [← average_conjugate, conjugate_mul, conjugate_involutive, mul_comm]

theorem average_self (p : ResidualPhasePolynomial) :
    average (conjugate p * p) =
      ((∫ q in residualPhaseCube, ‖phasePolynomialEval q p‖^2 : ℝ) : ℂ) := by
  calc
    average (conjugate p*p) = ∫ q in residualPhaseCube, phasePolynomialEval q (conjugate p*p) :=
      (integral_eval _).symm
    _ = ∫ q in residualPhaseCube, ((‖phasePolynomialEval q p‖^2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      refine ae_of_all _ (fun q => ?_)
      change phasePolynomialEval q (conjugate p*p) = ((‖phasePolynomialEval q p‖^2 : ℝ) : ℂ)
      have h : phasePolynomialEval q (conjugate p*p) =
          phasePolynomialEval q (conjugate p)*phasePolynomialEval q p := map_mul _ _ _
      rw [h,eval_conjugate,mul_comm]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := integral_ofReal (𝕜 := ℂ)

theorem dotProduct_matrix {ι : Type*} [Fintype ι] (p : ι → ResidualPhasePolynomial) (x : ι → ℂ) :
    star x ⬝ᵥ (matrix p *ᵥ x) =
      average (conjugate (linearCombination x p) * linearCombination x p) := by
  unfold dotProduct Matrix.mulVec matrix linearCombination conjugate
  simp only [dotProduct, Matrix.of_apply, Pi.star_apply, Complex.star_def, Finset.mul_sum, mul_assoc,
    map_sum, map_mul, MvPolynomial.map_C, Finset.sum_mul, average_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show MvPolynomial.C (conj (x i)) * (MvPolynomial.map (starRingEnd ℂ) (p i) *
      (MvPolynomial.C (x j) * p j)) =
      MvPolynomial.C (conj (x i)) *
        (MvPolynomial.map (starRingEnd ℂ) (p i) * p j) * MvPolynomial.C (x j) by ring]
  rw [average_mul_C, average_C_mul]
  ring

/-- Sum the row Gram matrices, then subtract the mass term for the scalar
multiplier. -/
def contrastMatrix {ι κ : Type*} [Fintype κ] (rows : κ → ι → ResidualPhasePolynomial)
    (target : ι → ResidualPhasePolynomial) (η : ℝ) : Matrix ι ι ℂ :=
  (∑ r, matrix (rows r)) - (η : ℂ) • matrix target

theorem contrastMatrix_isHermitian {ι κ : Type*} [Fintype κ]
    (rows : κ → ι → ResidualPhasePolynomial) (target : ι → ResidualPhasePolynomial) (η : ℝ) :
    (contrastMatrix rows target η).IsHermitian := by
  unfold contrastMatrix
  apply Matrix.IsHermitian.sub
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun i _ => matrix_isHermitian (rows i))
  · apply (matrix_isHermitian target).smul
    change conj (η : ℂ) = _
    simp

theorem dotProduct_contrastMatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (rows : κ → ι → ResidualPhasePolynomial) (target : ι → ResidualPhasePolynomial) (η : ℝ) (x : ι → ℂ) :
    star x ⬝ᵥ (contrastMatrix rows target η *ᵥ x) =
      ((∫ q in residualPhaseCube, (∑ r, ‖phasePolynomialEval q (linearCombination x (rows r))‖^2) -
        η*‖phasePolynomialEval q (linearCombination x target)‖^2 : ℝ) : ℂ) := by
  unfold contrastMatrix
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul]
  simp only [dotProduct_matrix, average_self, smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub]
  congr 1
  have hc (r : κ) : Continuous (fun q => ‖phasePolynomialEval q (linearCombination x (rows r))‖^2) :=
    (continuous_eval _).norm.pow 2
  have hp : Continuous (fun q => η*‖phasePolynomialEval q (linearCombination x target)‖^2) :=
    continuous_const.mul ((continuous_eval _).norm.pow 2)
  rw [integral_sub ((continuous_finsetSum _ fun r _ => hc r).continuousOn.integrableOn_compact
    residualPhaseCube_isCompact) (hp.continuousOn.integrableOn_compact residualPhaseCube_isCompact),
    integral_const_mul, integral_finsetSum _ (fun r _ => (hc r).continuousOn.integrableOn_compact
    residualPhaseCube_isCompact)]

theorem linearCombination_residualPolynomialRow {ι : Type*} [Fintype ι]
    (A : TrigTensor) (s : ℝ) (F : Finset Index) (m n : Index)
    (x : ι → ℂ) (p : ι → ResidualPhasePolynomial)
    (v : ι → Index → Index → ResidualPhasePolynomial) :
    linearCombination x (fun c => A.residualPolynomialRow s F (p c) (v c) m n) =
      A.residualPolynomialRow s F (linearCombination x p)
        (fun j k => linearCombination x (fun c => v c j k)) m n := by
  unfold linearCombination TrigTensor.residualPolynomialRow
  let entry (j : Index) := A.normalizedEntryPolynomial m j -
    MvPolynomial.C (if m = j then (s : ℂ) else 0)
  let δ : ResidualPhasePolynomial := MvPolynomial.C (if m = n then 1 else 0)
  change (∑ c, MvPolynomial.C (x c) * (δ*p c-∑ j ∈ F, entry j*v c j n)) =
    δ*(∑ c, MvPolynomial.C (x c)*p c)-∑ j ∈ F, entry j*(∑ c, MvPolynomial.C (x c)*v c j n)
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end PhasePolynomialGram
end PeriodicAcoustic
