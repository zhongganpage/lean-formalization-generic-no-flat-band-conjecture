import PeriodicAcoustic.Class53MatrixStencil

/-! Exact Parseval decomposition of a complex matrix field given by a
constant matrix and weighted finite Fourier squares. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

structure WeightedMatrixSquares (ι : Type*) where
  constant : MaterialMatrix
  factor : ι → MatrixStencil
  weight : ι → ℝ
  weight_nonneg : ∀ j, 0 ≤ weight j

/-- Materialize the exact constant plus finite matrix-square representation. -/
def WeightedMatrixSquares.field {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (x : Cell) : MaterialMatrix :=
  D.constant + ∑ j, (D.weight j : ℂ) •
    ((matrixStencilValue (D.factor j) x)ᴴ * matrixStencilValue (D.factor j) x)

private def matrixQuadratic (C : MaterialMatrix) (v : Fin 3 → ℂ) : ℂ :=
  star v ⬝ᵥ (C *ᵥ v)

private theorem matrixQuadratic_expand (C : MaterialMatrix) (v : Fin 3 → ℂ) :
    matrixQuadratic C v = ∑ i, ∑ j, C i j * inner ℂ (v i) (v j) := by
  simp only [matrixQuadratic,dotProduct,mulVec,Finset.mul_sum,Pi.star_apply,Complex.star_def,
    RCLike.inner_apply']
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem matrixQuadratic_gram (B : MaterialMatrix) (v : Fin 3 → ℂ) :
    matrixQuadratic (Bᴴ*B) v = ((∑ i, ‖(B *ᵥ v) i‖^2 : ℝ) : ℂ) := by
  unfold matrixQuadratic
  rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

/-- The real diagonal weak form for a complex matrix coefficient. -/
def matrixWeakEnergy (A : Cell → MaterialMatrix) {k : Phase} (u : FormVector k) : ℝ :=
  ∫ x : Cell, (matrixQuadratic (A x) (fun i => u.grad i x)).re

theorem matrixWeakEnergy_of_real (A : Field) (hA : BoundedField A) {k : Phase} (u : FormVector k) :
    matrixWeakEnergy (fun x => Matrix.of (fun i j => (A x i j : ℂ))) u = (weakForm A u u).re := by
  obtain ⟨b,hb⟩ := hA.bound
  have hInt : Integrable (fun x : Cell => pairing A x (fun i => u.grad i x) (fun j => u.grad j x)) := by
    unfold pairing
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    apply (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).bdd_mul
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hA.measurable i j)
    · simpa using hb i j
  unfold matrixWeakEnergy weakForm
  rw [← RCLike.re_eq_complex_re,← integral_re hInt]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change (matrixQuadratic (Matrix.of (fun i j => (A x i j : ℂ))) (fun i => u.grad i x)).re =
      (pairing A x (fun i => u.grad i x) (fun j => u.grad j x)).re
    rw [matrixQuadratic_expand]
    rfl

def constantMatrixEnergy (C : MaterialMatrix) {k : Phase} (u : FormVector k) : ℝ :=
  (∑ i, ∑ j, C i j * inner ℂ (u.grad i) (u.grad j)).re

private theorem constantMatrixQuadratic_integrable (C : MaterialMatrix) {k : Phase}
    (u : FormVector k) :
    Integrable (fun x : Cell => matrixQuadratic C (fun i => u.grad i x)) := by
  simp only [matrixQuadratic_expand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).const_mul (C i j)

private theorem constantMatrixEnergy_integral (C : MaterialMatrix) {k : Phase}
    (u : FormVector k) :
    (∫ x : Cell, (matrixQuadratic C (fun i => u.grad i x)).re) = constantMatrixEnergy C u := by
  change (∫ x : Cell, RCLike.re (matrixQuadratic C (fun i => u.grad i x))) = _
  rw [integral_re (constantMatrixQuadratic_integrable C u)]
  simp only [matrixQuadratic_expand,RCLike.re_eq_complex_re,constantMatrixEnergy]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).const_mul (C i j))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ =>
    (L2.integrable_inner (𝕜 := ℂ) (u.grad i) (u.grad j)).const_mul (C i j))]
  simp only [integral_const_mul,L2.inner_def]

theorem matrixWeakEnergy_eq_operators {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    {k : Phase} (u : FormVector k) :
    matrixWeakEnergy D.field u = constantMatrixEnergy D.constant u +
      ∑ j, D.weight j * ∑ i, ‖matrixStencilApply (D.factor j) u.grad i‖^2 := by
  let a (x : Cell) := (matrixQuadratic D.constant (fun i => u.grad i x)).re
  let b (j : ι) (x : Cell) := D.weight j * ∑ i, ‖matrixStencilApply (D.factor j) u.grad i x‖^2
  have ha : Integrable a := (constantMatrixQuadratic_integrable D.constant u).re
  have hi (j : ι) (i : Fin 3) : Integrable (fun x : Cell =>
      ‖matrixStencilApply (D.factor j) u.grad i x‖^2) :=
    (Lp.memLp (matrixStencilApply (D.factor j) u.grad i)).integrable_norm_pow (by decide : 2 ≠ 0)
  have hb (j : ι) : Integrable (b j) :=
    (integrable_finsetSum _ (fun i _ => hi j i)).const_mul _
  have hAE : ∀ᵐ x ∂(volume : Measure Cell), ∀ j i,
      matrixStencilApply (D.factor j) u.grad i x =
        (matrixStencilValue (D.factor j) x *ᵥ fun l => u.grad l x) i :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => matrixStencilApply_ae (D.factor j) u.grad i
  calc
    matrixWeakEnergy D.field u = ∫ x : Cell, a x+∑ j, b j x := by
      apply integral_congr_ae
      filter_upwards [hAE] with x hx
      simp only [WeightedMatrixSquares.field,matrixQuadratic,add_mulVec,sum_mulVec,smul_mulVec,
        dotProduct_add,dotProduct_sum,dotProduct_smul,smul_eq_mul,Complex.add_re,Complex.re_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← matrixQuadratic, matrixQuadratic_gram]
      simp only [b,hx,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    _ = _ := by
      rw [integral_add ha (integrable_finsetSum _ (fun j _ => hb j)),integral_finsetSum _ (fun j _ => hb j)]
      rw [show (∫ x, a x) = constantMatrixEnergy D.constant u from constantMatrixEnergy_integral _ _]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      unfold b
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi j i)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact (mass_fourierCoeff _).symm.trans (mass_eq_norm _)

/-- The exact constant kinetic diagonal at a Fourier label for any real phase. -/
def constantMatrixDiagonal (C : MaterialMatrix) (k : Phase) (r : Index) : ℝ :=
  (matrixQuadratic C (fun j => (momentum k r j : ℂ))).re

theorem constantMatrixDiagonal_hasSum (C : MaterialMatrix) {k : Phase} (u : FormVector k) :
    HasSum (fun r => constantMatrixDiagonal C k r*‖mFourierCoeff u.val r‖^2)
      (constantMatrixEnergy C u) := by
  have hs : HasSum (fun r : Index => ∑ i, ∑ j,
      C i j*(conj (mFourierCoeff (u.grad i) r)*mFourierCoeff (u.grad j) r))
      (∑ i, ∑ j, C i j*inner ℂ (u.grad i) (u.grad j)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    have hij := hasSum_prod_mFourierCoeff (u.grad i) (u.grad j)
    have hParseval : HasSum (fun r => conj (mFourierCoeff (u.grad i) r)*mFourierCoeff (u.grad j) r)
        (inner ℂ (u.grad i) (u.grad j)) := by
      simpa only [L2.inner_def,RCLike.inner_apply'] using hij
    exact hParseval.mul_left (C i j)
  apply (Complex.reCLM.hasSum hs).congr_fun
  intro r
  symm
  simp only [Complex.reCLM_apply,Complex.re_sum,constantMatrixDiagonal,matrixQuadratic_expand,
    Finset.sum_mul,RCLike.inner_apply',u.grad_coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  let z := mFourierCoeff u.val r
  have he : C i j*(conj ((momentum k r i : ℂ)*z)*((momentum k r j : ℂ)*z)) =
      (C i j*(conj (momentum k r i : ℂ)*(momentum k r j : ℂ)))*(‖z‖^2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,map_mul]
    ring
  change (C i j*(conj ((momentum k r i : ℂ)*z)*((momentum k r j : ℂ)*z))).re = _
  rw [he]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,z]

/-- Complete Fourier expansion of the actual matrix weak form. -/
theorem matrixWeakEnergy_eq_rows {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    {k : Phase} (u : FormVector k) :
    matrixWeakEnergy D.field u =
      (∑' r, constantMatrixDiagonal D.constant k r*‖mFourierCoeff u.val r‖^2)+
        ∑ j, ∑' l, D.weight j * ∑ i, ‖matrixStencilRow (D.factor j) k (mFourierCoeff u.val) l i‖^2 := by
  rw [matrixWeakEnergy_eq_operators,← (constantMatrixDiagonal_hasSum D.constant u).tsum_eq]
  congr 1
  exact Finset.sum_congr rfl fun j _ => ((matrixStencilRow_hasSum (D.factor j) u).mul_left
    (D.weight j)).tsum_eq.symm

end PeriodicAcoustic.Class53
