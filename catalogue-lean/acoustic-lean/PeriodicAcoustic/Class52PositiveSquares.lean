import PeriodicAcoustic.Class49
import PeriodicAcoustic.ScalarLeibniz

/-! The exact positive Fourier-square stencils of the fixed Class 49
conductivity, with the Class 52 normalization. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class52

open Class49
attribute [local instance] circleHaarMeasureSpace

/-- The integers obtained by multiplying each positive square weight by
200. -/
def squareWeightNumerator : Fin 5 → ℕ := ![98,10,5,15,10]

/-- The literal exponent offsets and Gaussian-integer amplitudes of the
five stencil factors. -/
def squareStencil : Fin 5 → List (Index × ℂ) :=
  ![[(0,1),(g 2 0 1,1)],
    [(0,1),(g 0 1 0,-1)],
    [(0,1),(g 0 1 1,-1)],
    [(0,1),(g 0 1 0,-1),(g 1 1 0,1),(g 1 2 0,-1)],
    [(0,1),(g 0 1 0,-1),(g 1 1 1,-Complex.I),(g 1 2 1,Complex.I)]]

/-- The finite Fourier polynomial attached to a stencil. -/
def stencilValue (L : List (Index × ℂ)) (x : Cell) : ℂ :=
  (L.map (fun p => p.2*mFourier p.1 x)).sum

private theorem normSq_character (r : Index) (x : Cell) :
    Complex.normSq (mFourier r x) = 1 := by
  have h : ‖mFourier r x‖ = 1 := by
    simp [mFourier,Fin.prod_univ_three,fourier_apply,Circle.norm_coe]
  rw [Complex.normSq_eq_norm_sq,h,one_pow]

private theorem normSq_one_add_character (r : Index) (x : Cell) :
    Complex.normSq (1+mFourier r x) = 2+2*cosine r x := by
  have h := normSq_character r x
  simp only [cosine,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,zero_add] at h ⊢
  nlinarith only [h]

private theorem normSq_one_sub_character (r : Index) (x : Cell) :
    Complex.normSq (1-mFourier r x) = 2*(1-cosine r x) := by
  have h := normSq_character r x
  simp only [cosine,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,zero_sub] at h ⊢
  nlinarith only [h]

private theorem normSq_one_sub_I_character (r : Index) (x : Cell) :
    Complex.normSq (1-Complex.I*mFourier r x) = 2+2*sine r x := by
  have h := normSq_character r x
  simp only [sine,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,sub_neg_eq_add] at h ⊢
  nlinarith only [h]

/-- The fourth stencil is the product of the first transverse difference
and the first axial cosine factor. -/
theorem squareStencil_three_value (x : Cell) :
    stencilValue (squareStencil 3) x =
      (1-mFourier (g 0 1 0) x)*(1+mFourier (g 1 1 0) x) := by
  have h : g 0 1 0+g 1 1 0 = g 1 2 0 := by decide +kernel
  have hsum := congrArg (fun n => mFourier n x) h
  rw [mFourier_add] at hsum
  simp [squareStencil,stencilValue,mFourier_zero,← hsum]
  ring

/-- The fifth stencil is the first transverse difference times the
phase-shifted sine factor. -/
theorem squareStencil_four_value (x : Cell) :
    stencilValue (squareStencil 4) x =
      (1-mFourier (g 0 1 0) x)*(1-Complex.I*mFourier (g 1 1 1) x) := by
  have h : g 0 1 0+g 1 1 1 = g 1 2 1 := by decide +kernel
  have hsum := congrArg (fun n => mFourier n x) h
  rw [mFourier_add] at hsum
  simp [squareStencil,stencilValue,mFourier_zero,← hsum]
  ring

/-- The catalogue's five positive stencil squares reproduce the fixed
axial coefficient exactly, including the constant floor. -/
theorem alpha_eq_positive_stencil_squares (x : Cell) :
    alpha x = 1/50 + ∑ j : Fin 5,
      (squareWeightNumerator j : ℝ)/200 * Complex.normSq (stencilValue (squareStencil j) x) := by
  have hFirst : stencilValue (squareStencil 0) x = 1 + mFourier (g 2 0 1) x := by
    simp [stencilValue,squareStencil,mFourier_zero]
  have hSecond : stencilValue (squareStencil 1) x = 1 - mFourier (g 0 1 0) x := by
    simp [stencilValue,squareStencil,mFourier_zero,sub_eq_add_neg]
  have hThird : stencilValue (squareStencil 2) x = 1 - mFourier (g 0 1 1) x := by
    simp [stencilValue,squareStencil,mFourier_zero,sub_eq_add_neg]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change alpha x = 1/50 + ((98:ℝ)/200*Complex.normSq (stencilValue (squareStencil 0) x) +
    ((10:ℝ)/200*Complex.normSq (stencilValue (squareStencil 1) x) +
    ((5:ℝ)/200*Complex.normSq (stencilValue (squareStencil 2) x) +
    ((15:ℝ)/200*Complex.normSq (stencilValue (squareStencil 3) x) +
    (10:ℝ)/200*Complex.normSq (stencilValue (squareStencil 4) x)))))
  simp only [hFirst,hSecond,hThird,squareStencil_three_value,squareStencil_four_value,map_mul,
    normSq_one_add_character,normSq_one_sub_character,normSq_one_sub_I_character,alpha]
  ring

/-- The five stencil factors realize the axial entry of the frozen
physical tensor at every point. -/
theorem tensor_axial_eq_positive_stencil_squares (x : Cell) :
    tensor.field x 0 0 = 1/50 + ∑ j : Fin 5,
      (squareWeightNumerator j : ℝ)/200 * Complex.normSq (stencilValue (squareStencil j) x) :=
  (field_axial x).trans (alpha_eq_positive_stencil_squares x)


/-- The physical L² operator of a finite stencil factor. -/
def stencilOperator (L : List (Index × ℂ)) : CellL2 →L[ℂ] CellL2 :=
  (L.map (fun p => p.2 • characterL2Mul p.1)).sum

/-- The actual stencil output on an arbitrary physical L² input is the
finite convolution by the stored offsets and amplitudes. -/
theorem stencilOperator_coefficient (L : List (Index × ℂ)) (u : CellL2) (n : Index) :
    mFourierCoeff (stencilOperator L u) n =
      (L.map (fun p => p.2*mFourierCoeff u (n-p.1))).sum := by
  induction L with
  | nil =>
    simp only [stencilOperator,List.map_nil,List.sum_nil,zero_apply]
    rw [← coefficientCLM_apply,map_zero]
  | cons p L ih =>
    change mFourierCoeff ((p.2 • characterL2Mul p.1+stencilOperator L) u) n =
      p.2*mFourierCoeff u (n-p.1)+(L.map (fun p => p.2*mFourierCoeff u (n-p.1))).sum
    rw [add_apply,smul_apply,← coefficientCLM_apply n (_+_),map_add,map_smul]
    simp only [smul_eq_mul,coefficientCLM_apply,characterL2Mul_coeff,ih]

/-- This is the retention rule for each lower comparison output. Inputs
at axial label zero are absent from the differentiated coefficients. -/
def retainStencilOutput (L : List (Index × ℂ)) (F : Finset Index) (n : Index) : Prop :=
  ∀ p ∈ L, (n-p.1) 0 ≠ 0 → n-p.1 ∈ F

/-- Every retained lower-comparison row uses only entries from its
finite input set and hence has exactly the same value as the full
stencil row on a zero-axial-coefficient input. -/
theorem stencilOperator_coefficient_eq_restricted_of_retained
    (L : List (Index × ℂ)) (F : Finset Index) (u : CellL2) (n : Index)
    (hZero : ∀ r : Index, r 0 = 0 → mFourierCoeff u r = 0)
    (hRet : retainStencilOutput L F n) :
    mFourierCoeff (stencilOperator L u) n =
      (L.map (fun p => if n-p.1 ∈ F then p.2*mFourierCoeff u (n-p.1) else 0)).sum := by
  rw [stencilOperator_coefficient]
  congr 1
  apply List.map_congr_left
  intro p hp
  by_cases h : n-p.1 ∈ F
  · simp only [h,ite_true]
  · have h0 : (n-p.1) 0 = 0 := Classical.byContradiction fun h' => h (hRet p hp h')
    simp only [h,ite_false,hZero _ h0,mul_zero]


private theorem characterL2Mul_basis_shift (q r : Index) :
    characterL2Mul q (mFourierBasis r) = mFourierBasis (r+q) := by
  classical
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,characterL2Mul_coeff]
  rw [← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply,
    ← mFourierBasis_repr,HilbertBasis.repr_self,lp.single_apply,Pi.single_apply]
  simp only [sub_eq_iff_eq_add]

private theorem inner_basis_stencilOperator (L : List (Index × ℂ)) (r m : Index) :
    inner ℂ (mFourierBasis r) (stencilOperator L (mFourierBasis m)) =
      (L.map (fun p => if r = m+p.1 then p.2 else 0)).sum := by
  induction L with
  | nil =>
    change inner ℂ (mFourierBasis r) (0 : CellL2) = 0
    exact inner_zero_right _
  | cons p L ih =>
    change inner ℂ (mFourierBasis r)
      (p.2 • characterL2Mul p.1 (mFourierBasis m)+stencilOperator L (mFourierBasis m)) =
      (if r = m+p.1 then p.2 else 0)+(L.map (fun q => if r = m+q.1 then q.2 else 0)).sum
    rw [inner_add_right,inner_smul_right,characterL2Mul_basis_shift,
      orthonormal_iff_ite.mp mFourierBasis.orthonormal,ih]
    by_cases h : r = m+p.1 <;> simp only [h,ite_true,ite_false,mul_one,mul_zero]

/-- The Gram entry of two input modes is a sum over the pairs of
offsets that produce an identical output label. -/
def stencilModeGram (L₁ L₂ : List (Index × ℂ)) (r m : Index) : ℂ :=
  (L₁.map (fun p => (L₂.map (fun q =>
    if r+p.1 = m+q.1 then conj p.2*q.2 else 0)).sum)).sum

theorem stencilOperator_inner_modes (L₁ L₂ : List (Index × ℂ)) (r m : Index) :
    inner ℂ (stencilOperator L₁ (mFourierBasis r)) (stencilOperator L₂ (mFourierBasis m)) =
      stencilModeGram L₁ L₂ r m := by
  induction L₁ with
  | nil =>
    change inner ℂ (0 : CellL2) (stencilOperator L₂ (mFourierBasis m)) = 0
    exact inner_zero_left _
  | cons p L ih =>
    change inner ℂ
      (p.2 • characterL2Mul p.1 (mFourierBasis r)+stencilOperator L (mFourierBasis r))
      (stencilOperator L₂ (mFourierBasis m)) =
        (L₂.map (fun q => if r+p.1 = m+q.1 then conj p.2*q.2 else 0)).sum+stencilModeGram L L₂ r m
    rw [inner_add_left,inner_smul_left,characterL2Mul_basis_shift,inner_basis_stencilOperator,ih]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro q _
    by_cases h : r+p.1 = m+q.1 <;> simp only [h,ite_true,ite_false,mul_zero]

/-- In units of pi squared, the stencil contributes the catalogue's
coefficient to the physical axial-gradient matrix entry after scaling
the matrix by 50. -/
theorem squareStencil_normalized_gradient_entry (j : Fin 5) (k : Phase) (hk : k 0 = 0)
    (r m : Index) :
    ((50:ℂ)*((squareWeightNumerator j : ℕ) : ℂ)/200/((Real.pi:ℂ)^2)) *
      inner ℂ (stencilOperator (squareStencil j) ((modeVector k r).grad 0))
        (stencilOperator (squareStencil j) ((modeVector k m).grad 0)) =
      ((squareWeightNumerator j : ℕ) : ℂ)*(r 0:ℂ)*(m 0:ℂ)*
        stencilModeGram (squareStencil j) (squareStencil j) r m := by
  have hGrad (n : Index) : (modeVector k n).grad 0 =
      (((2*Real.pi*(n 0 : ℝ) : ℝ):ℂ)) • mFourierBasis n := by
    simp [modeVector,momentum,hk]
  rw [hGrad,hGrad,map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    stencilOperator_inner_modes]
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp [hπ]
  ring

end PeriodicAcoustic.Class52
