import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-! Exact congruence certificates for finite symmetric comparison matrices.
The signs count maximal strictly positive and negative subspaces; zero pivots
therefore cause no ambiguity about endpoint eigenvalues. -/

open Matrix QuadraticMap
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem form_apply (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ (A *ᵥ x) :=
  Matrix.toLinearMap₂'_apply' _ _ _

/-- Inertia is invariant under any verified nonsingular congruence. A supplied
left inverse suffices; the weight vector may contain zero entries. -/
theorem signature_of_congruence (A T V : Matrix ι ι ℝ) (d : ι → ℝ)
    (hi : V * T = 1) (ha : A = Tᵀ * diagonal d * T) :
    sigNeg A.toQuadraticForm' = {i | d i < 0}.ncard ∧
      sigPos A.toQuadraticForm' = {i | 0 < d i}.ncard := by
  have hinj : Function.Injective T.mulVecLin := by
    apply Function.LeftInverse.injective (g := V.mulVecLin)
    intro x
    change V *ᵥ (T *ᵥ x) = x
    rw [mulVec_mulVec, hi, one_mulVec]
  let e := LinearEquiv.ofBijective T.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hq : Equivalent A.toQuadraticForm' (QuadraticMap.weightedSumSquares ℝ d) := by
    refine ⟨{ e with map_app' := fun x => ?_ }⟩
    rw [form_apply, ha, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    change QuadraticMap.weightedSumSquares ℝ d (T *ᵥ x) =
      (T *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (T *ᵥ x))
    rw [QuadraticMap.weightedSumSquares_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal, smul_eq_mul]; ring
  exact ⟨QuadraticForm.sigNeg_of_equiv_weightedSumSquares hq,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hq⟩

/-- Rational data checked by exact matrix multiplication. -/
structure RationalFactor (ι : Type*) where
  transform : Matrix ι ι ℚ
  leftInverse : Matrix ι ι ℚ
  pivots : ι → ℚ

def RationalFactor.passes (c : RationalFactor ι) (A : Matrix ι ι ℚ) : Bool :=
  decide (c.leftInverse * c.transform = 1 ∧ A = c.transformᵀ * diagonal c.pivots * c.transform)

def RationalFactor.negativeCount (c : RationalFactor ι) : ℕ :=
  (Finset.univ.filter fun i => c.pivots i < 0).card

def RationalFactor.positiveCount (c : RationalFactor ι) : ℕ :=
  (Finset.univ.filter fun i => 0 < c.pivots i).card

/-- Rational comparison data interpreted over the real scalar field. -/
noncomputable def realMatrix (A : Matrix ι ι ℚ) : Matrix ι ι ℝ :=
  (Rat.castHom ℝ).mapMatrix A

theorem RationalFactor.sound (c : RationalFactor ι) (A : Matrix ι ι ℚ)
    (h : c.passes A = true) :
    sigNeg (realMatrix A).toQuadraticForm' = c.negativeCount ∧
      sigPos (realMatrix A).toQuadraticForm' = c.positiveCount := by
  obtain ⟨hinv, hmat⟩ := of_decide_eq_true h
  let f := (Rat.castHom ℝ).mapMatrix (m := ι)
  let d : ι → ℝ := fun i => (c.pivots i : ℝ)
  have hdiag : f (diagonal c.pivots) = diagonal d := by
    ext i j
    by_cases h : i = j <;> simp [f, d, RingHom.mapMatrix_apply, h]
  have ht : f c.transformᵀ = (f c.transform)ᵀ := rfl
  have hI : f c.leftInverse * f c.transform = 1 := by rw [← map_mul, hinv, map_one]
  have hA : f A = (f c.transform)ᵀ * diagonal d * f c.transform := by
    rw [hmat, map_mul, map_mul, ht, hdiag]
  have hs := signature_of_congruence _ _ _ _ hI hA
  have hn : {i | d i < 0} = ((Finset.univ.filter fun i => c.pivots i < 0) : Set ι) := by
    ext i
    simp [d]
  have hp : {i | 0 < d i} = ((Finset.univ.filter fun i => 0 < c.pivots i) : Set ι) := by
    ext i
    simp [d]
  simpa only [hn, hp, Set.ncard_coe_finset, realMatrix, RationalFactor.negativeCount,
    RationalFactor.positiveCount, f] using hs

/-- Form order reverses the negative index. In particular a lower comparison
can only have additional negative directions. -/
theorem sigNeg_antitone {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    {Q P : QuadraticForm ℝ M} (h : ∀ x, Q x ≤ P x) : sigNeg P ≤ sigNeg Q := by
  obtain ⟨V, hd, hV⟩ := exists_finrank_eq_sigNeg_and_negDef P
  rw [← hd]
  apply le_sigNeg_of_negDef
  intro v hv
  exact (hV v hv).trans_le (neg_le_neg (h v))

namespace Example

def comparison : Matrix (Fin 3) (Fin 3) ℚ := !![2, 1, 0; 1, -1, 3; 0, 3, -6]

def factor : RationalFactor (Fin 3) where
  transform := !![1, 1/2, 0; 0, 1, -2; 0, 0, 1]
  leftInverse := !![1, -1/2, -1; 0, 1, 2; 0, 0, 1]
  pivots := ![2, -3/2, 0]

theorem passes : factor.passes comparison = true := by decide +kernel

theorem rejected_changed_pivot :
    ({ factor with pivots := ![2, -3/2, 1] }).passes comparison = false := by decide +kernel

/-- The singular example has one positive direction, one negative direction
and a zero pivot. -/
theorem indices : sigNeg (realMatrix comparison).toQuadraticForm' = 1 ∧
    sigPos (realMatrix comparison).toQuadraticForm' = 1 := by
  have h := factor.sound comparison passes
  have hn : factor.negativeCount = 1 := by decide +kernel
  have hp : factor.positiveCount = 1 := by decide +kernel
  exact ⟨h.1.trans hn, h.2.trans hp⟩

end Example
end PeriodicAcoustic.Inertia
