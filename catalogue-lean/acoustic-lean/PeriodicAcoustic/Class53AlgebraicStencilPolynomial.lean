import PeriodicAcoustic.Class53FiniteWienerApproximation
import Mathlib.FieldTheory.AlgebraicClosure

/-! Coefficient-field preservation under finite matrix Fourier polynomial
evaluation, including the rational half-binomial truncations. -/

noncomputable section

open UnitAddTorus Matrix
open scoped Polynomial PowerSeries Matrix

namespace PeriodicAcoustic.Class53

/-- Each stored stencil coefficient lies in the indicated scalar field. -/
def MatrixStencil.CoefficientsIn (L : MatrixStencil) (K : Subfield ℂ) : Prop :=
  ∀ p ∈ L, ∀ i j, p.2 i j ∈ K

theorem MatrixStencil.CoefficientsIn.append {K : Subfield ℂ} {L M : MatrixStencil}
    (hL : L.CoefficientsIn K) (hM : M.CoefficientsIn K) : (L++M).CoefficientsIn K :=
  fun p hp i j => (List.mem_append.mp hp).elim (fun h => hL p h i j) (fun h => hM p h i j)

theorem MatrixStencil.CoefficientsIn.product {K : Subfield ℂ} {L M : MatrixStencil}
    (hL : L.CoefficientsIn K) (hM : M.CoefficientsIn K) :
    (matrixStencilProduct L M).CoefficientsIn K := by
  intro p hp i j
  unfold matrixStencilProduct at hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  change (q.2 * r.2) i j ∈ K
  rw [Matrix.mul_apply]
  exact K.sum_mem fun k _ => K.mul_mem (hL q hq i k) (hM r hr k j)

theorem MatrixStencil.coefficientsIn_constant {K : Subfield ℂ} {a : ℂ} (ha : a ∈ K) :
    MatrixStencil.CoefficientsIn [(0, a • (1 : MaterialMatrix))] K := by
  intro p hp i j
  simp only [List.mem_singleton] at hp
  subst p
  by_cases h : i = j
  · subst j
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using ha
  · simpa only [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero] using K.zero_mem

theorem MatrixStencil.CoefficientsIn.power {K : Subfield ℂ} {L : MatrixStencil}
    (hL : L.CoefficientsIn K) (k : ℕ) : (matrixStencilPower L k).CoefficientsIn K := by
  induction k with
  | zero => simpa only [matrixStencilPower, one_smul] using MatrixStencil.coefficientsIn_constant K.one_mem
  | succ k ih => exact hL.product ih

/-- A rational polynomial in a finite Fourier matrix can be evaluated
by a finite stencil, without extending its scalar coefficient field. -/
theorem exists_matrixStencil_ratPolynomial (K : Subfield ℂ) (L : MatrixStencil)
    (hL : L.CoefficientsIn K) (p : ℚ[X]) :
    ∃ B : MatrixStencil, B.CoefficientsIn K ∧ ∀ x,
      matrixStencilValue B x = Polynomial.aeval (matrixStencilValue L x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hPK,hP⟩ := hp
    obtain ⟨Q,hQK,hQ⟩ := hq
    exact ⟨P++Q,hPK.append hQK,fun x => by rw [matrixStencilValue_append,hP,hQ,map_add]⟩
  | monomial k a =>
    let C : MatrixStencil := [(0, (a : ℂ) • (1 : MaterialMatrix))]
    have hC : C.CoefficientsIn K := MatrixStencil.coefficientsIn_constant (SubfieldClass.ratCast_mem K a)
    refine ⟨matrixStencilProduct C (matrixStencilPower L k),hC.product (hL.power k),fun x => ?_⟩
    have hValue : matrixStencilValue C x = (a : ℂ) • (1 : MaterialMatrix) := by
      simp [C,matrixStencilValue_cons,matrixStencilValue_nil,mFourier_zero]
    rw [matrixStencilProduct_value,hValue,matrixStencilPower_value,Polynomial.aeval_monomial,
      IsScalarTower.algebraMap_apply ℚ ℂ MaterialMatrix, Algebra.algebraMap_eq_smul_one]
    simp

/-- The finite half-binomial polynomial has rational coefficients. -/
def rationalHalfBinomialTruncation (N : ℕ) : ℚ[X] :=
  PowerSeries.trunc (N+1) (PowerSeries.binomialSeries ℚ (1/2 : ℚ))

theorem rationalHalfBinomialTruncation_map (N : ℕ) :
    (rationalHalfBinomialTruncation N).map (algebraMap ℚ ℝ) = halfBinomialTruncation N := by
  ext k
  rw [Polynomial.coeff_map, rationalHalfBinomialTruncation, halfBinomialTruncation,
    PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split
  · change algebraMap ℚ ℝ (PowerSeries.coeff k (PowerSeries.binomialSeries ℚ (1/2 : ℚ))) =
      PowerSeries.coeff k (PowerSeries.binomialSeries ℝ (1/2 : ℝ))
    simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, Ring.map_choose]
    congr 1
    norm_num
  · simp

theorem exists_matrixStencil_halfBinomial (K : Subfield ℂ) (L : MatrixStencil)
    (hL : L.CoefficientsIn K) (N : ℕ) :
    ∃ B : MatrixStencil, B.CoefficientsIn K ∧ ∀ x,
      matrixStencilValue B x = Polynomial.aeval (matrixStencilValue L x) (halfBinomialTruncation N) := by
  obtain ⟨B,hBK,hB⟩ := exists_matrixStencil_ratPolynomial K L hL (rationalHalfBinomialTruncation N)
  refine ⟨B,hBK,fun x => ?_⟩
  rw [hB, Polynomial.aeval_eq_aeval_map
    (IsScalarTower.algebraMap_eq ℚ ℝ MaterialMatrix).symm, rationalHalfBinomialTruncation_map]

end PeriodicAcoustic.Class53
