import PeriodicAcoustic.Class63AxialStencilData
import PeriodicAcoustic.Class63WindowData

/-! The exact centered four-row material and the eight-row Hermitian
lift. All Fourier products are formed before transverse compression. -/

noncomputable section

open Matrix UnitAddTorus
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class63

open Class59

abbrev AxialBlock := Matrix (Fin 4) (Fin 4) ℂ
abbrev LiftRow := Bool × Fin 4

/-- The actual normalized axial material entry. -/
def axialSymbol (n m : ℤ) (y : Class43.TransverseCell) : ℂ :=
  Class56.shiftedAxialMomentum n*Class56.shiftedAxialMomentum m*
    Class37.axialSliceFourierCoeff Class49.alpha y (n-m)

def coreAxialSymbol (y : Class43.TransverseCell) : AxialBlock :=
  fun i j => axialSymbol (coreAxialLabel i) (coreAxialLabel j) y

def leftBoundarySymbol (y : Class43.TransverseCell) : AxialBlock :=
  fun i j => axialSymbol (coreAxialLabel i) (tailAxialLabel j) y

def rightBoundarySymbol (y : Class43.TransverseCell) : AxialBlock :=
  fun i j => axialSymbol (tailAxialLabel i) (coreAxialLabel j) y

def tailInverseDiagonal : AxialBlock :=
  Matrix.diagonal fun t => (((tailWeight t)⁻¹ : ℚ) : ℂ)

def tailSignedInverseDiagonal : AxialBlock :=
  Matrix.diagonal fun t => ((tailSign t*(tailWeight t)⁻¹ : ℚ) : ℂ)

/-- The bounded material part of the centered operator M₀. -/
def centeredCoreSymbol (y : Class43.TransverseCell) : AxialBlock :=
  coreAxialSymbol y+(Complex.I/2) •
    (leftBoundarySymbol y*tailSignedInverseDiagonal*rightBoundarySymbol y)

def rightBoundaryGram (y : Class43.TransverseCell) : AxialBlock :=
  (rightBoundarySymbol y)ᴴ*tailInverseDiagonal*rightBoundarySymbol y

def leftBoundaryGram (y : Class43.TransverseCell) : AxialBlock :=
  leftBoundarySymbol y*tailInverseDiagonal*(leftBoundarySymbol y)ᴴ

/-- The bounded part of the lifted Hermitian operator, with the first
copy indexed by false and the second copy indexed by true. -/
def liftedPotentialSymbol (y : Class43.TransverseCell) : Matrix LiftRow LiftRow ℂ
  | (false,i), (false,j) => (-1/2 : ℂ)*rightBoundaryGram y i j
  | (true,i), (true,j) => (-1/2 : ℂ)*leftBoundaryGram y i j
  | (true,i), (false,j) => -centeredCoreSymbol y i j
  | (false,i), (true,j) => -conj (centeredCoreSymbol y j i)

private def rationalScalar (r : ℚ) : GaussianRat := QuadraticAlgebra.C r

private def sumStencil (f : Fin 4 → TransverseStencil) : TransverseStencil :=
  (List.ofFn f).flatten

private theorem eval_flatten_ofFn {k : ℕ} (f : Fin k → TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (List.ofFn f).flatten y = ∑ i, stencilEval (f i) y := by
  induction k with
  | zero => simp [stencilEval]
  | succ k ih => rw [List.ofFn_succ,List.flatten_cons,stencilEval_append,ih,Fin.sum_univ_succ]

private theorem stencilEval_sumStencil (f : Fin 4 → TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (sumStencil f) y = ∑ i, stencilEval (f i) y :=
  eval_flatten_ofFn f y

private def weightedStencilProduct (d : Fin 4 → ℚ)
    (L R : Fin 4 → TransverseStencil) : TransverseStencil :=
  sumStencil fun i => stencilScale (rationalScalar (d i)) (stencilMul (L i) (R i))

private theorem matrix_diagonalProduct_apply (L R : AxialBlock) (d : Fin 4 → ℚ) (i j : Fin 4) :
    (L*Matrix.diagonal (fun t => (d t : ℂ))*R) i j =
      ∑ t, (d t : ℂ)*(L i t*R t j) := by
  rw [Matrix.mul_apply (M := L*Matrix.diagonal (fun t => (d t : ℂ))) (N := R)]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_diagonal]
  ring

private theorem weightedStencilProduct_eval (d : Fin 4 → ℚ)
    (L R : Fin 4 → TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (weightedStencilProduct d L R) y =
      ∑ i, (d i : ℂ)*(stencilEval (L i) y*stencilEval (R i) y) := by
  simp only [weightedStencilProduct,stencilEval_sumStencil,stencilEval_scale,
    stencilEval_mul,rationalScalar,GaussianRat.toComplex_real]

def leftBoundaryStencil (i j : Fin 4) : TransverseStencil :=
  normalizedAxialStencil (coreAxialLabel i) (tailAxialLabel j)

def rightBoundaryStencil (i j : Fin 4) : TransverseStencil :=
  normalizedAxialStencil (tailAxialLabel i) (coreAxialLabel j)

@[simp] theorem leftBoundaryStencil_eval (i j : Fin 4) (y : Class43.TransverseCell) :
    stencilEval (leftBoundaryStencil i j) y = leftBoundarySymbol y i j :=
  normalizedAxialStencil_eval _ _ _

@[simp] theorem rightBoundaryStencil_eval (i j : Fin 4) (y : Class43.TransverseCell) :
    stencilEval (rightBoundaryStencil i j) y = rightBoundarySymbol y i j :=
  normalizedAxialStencil_eval _ _ _

def centeredCoreStencil (i j : Fin 4) : TransverseStencil :=
  normalizedAxialStencil (coreAxialLabel i) (coreAxialLabel j) ++
    stencilScale ⟨0,1/2⟩ (weightedStencilProduct (fun t => tailSign t*(tailWeight t)⁻¹)
      (leftBoundaryStencil i) (fun t => rightBoundaryStencil t j))

def rightBoundaryGramStencil (i j : Fin 4) : TransverseStencil :=
  weightedStencilProduct (fun t => (tailWeight t)⁻¹)
    (fun t => stencilStar (rightBoundaryStencil t i)) (fun t => rightBoundaryStencil t j)

def leftBoundaryGramStencil (i j : Fin 4) : TransverseStencil :=
  weightedStencilProduct (fun t => (tailWeight t)⁻¹)
    (leftBoundaryStencil i) (fun t => stencilStar (leftBoundaryStencil j t))

@[simp] theorem centeredCoreStencil_eval (i j : Fin 4) (y : Class43.TransverseCell) :
    stencilEval (centeredCoreStencil i j) y = centeredCoreSymbol y i j := by
  have hI : GaussianRat.toComplex ⟨0,1/2⟩ = Complex.I/2 := by
    apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  simp only [centeredCoreStencil,stencilEval_append,stencilEval_scale,hI,weightedStencilProduct_eval,
    leftBoundaryStencil_eval,rightBoundaryStencil_eval,centeredCoreSymbol,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,tailSignedInverseDiagonal,matrix_diagonalProduct_apply,
    coreAxialSymbol,axialSymbol,normalizedAxialStencil_eval]

@[simp] theorem rightBoundaryGramStencil_eval (i j : Fin 4) (y : Class43.TransverseCell) :
    stencilEval (rightBoundaryGramStencil i j) y = rightBoundaryGram y i j := by
  simp only [rightBoundaryGramStencil,weightedStencilProduct_eval,stencilEval_star,rightBoundaryStencil_eval,
    rightBoundaryGram,tailInverseDiagonal,matrix_diagonalProduct_apply,Matrix.conjTranspose_apply,Complex.star_def]

@[simp] theorem leftBoundaryGramStencil_eval (i j : Fin 4) (y : Class43.TransverseCell) :
    stencilEval (leftBoundaryGramStencil i j) y = leftBoundaryGram y i j := by
  simp only [leftBoundaryGramStencil,weightedStencilProduct_eval,stencilEval_star,leftBoundaryStencil_eval,
    leftBoundaryGram,tailInverseDiagonal,matrix_diagonalProduct_apply,Matrix.conjTranspose_apply,Complex.star_def]

/-- Exact Gaussian-rational entries of the eight-row potential. -/
def liftedPotentialStencil : LiftRow → LiftRow → TransverseStencil
  | (false,i), (false,j) => stencilScale (rationalScalar (-1/2)) (rightBoundaryGramStencil i j)
  | (true,i), (true,j) => stencilScale (rationalScalar (-1/2)) (leftBoundaryGramStencil i j)
  | (true,i), (false,j) => stencilScale (rationalScalar (-1)) (centeredCoreStencil i j)
  | (false,i), (true,j) => stencilScale (rationalScalar (-1)) (stencilStar (centeredCoreStencil j i))

theorem liftedPotentialStencil_eval (i j : LiftRow) (y : Class43.TransverseCell) :
    stencilEval (liftedPotentialStencil i j) y = liftedPotentialSymbol y i j := by
  rcases i with ⟨s,i⟩
  rcases j with ⟨t,j⟩
  cases s <;> cases t <;>
    simp [liftedPotentialStencil,liftedPotentialSymbol,rationalScalar]

private theorem tailInverseDiagonal_isHermitian : tailInverseDiagonal.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr (fun _ => Complex.conj_ofReal _)

private theorem rightBoundaryGram_isHermitian (y : Class43.TransverseCell) :
    (rightBoundaryGram y).IsHermitian := by
  change (rightBoundaryGram y)ᴴ = rightBoundaryGram y
  rw [rightBoundaryGram,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,tailInverseDiagonal_isHermitian.eq,mul_assoc]

private theorem leftBoundaryGram_isHermitian (y : Class43.TransverseCell) :
    (leftBoundaryGram y).IsHermitian := by
  change (leftBoundaryGram y)ᴴ = leftBoundaryGram y
  rw [leftBoundaryGram,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,tailInverseDiagonal_isHermitian.eq,mul_assoc]

theorem liftedPotentialSymbol_isHermitian (y : Class43.TransverseCell) :
    (liftedPotentialSymbol y).IsHermitian := by
  have hHalf : conj (-1/2 : ℂ) = (-1/2 : ℂ) := by
    rw [show (-1/2 : ℂ) = ((-1/2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  apply Matrix.IsHermitian.ext
  rintro ⟨s,i⟩ ⟨t,j⟩
  cases s <;> cases t
  · change conj ((-1/2 : ℂ)*rightBoundaryGram y j i) = (-1/2)*rightBoundaryGram y i j
    have h : conj (rightBoundaryGram y j i) = rightBoundaryGram y i j :=
      (rightBoundaryGram_isHermitian y).apply i j
    rw [map_mul,h,hHalf]
  · simp [liftedPotentialSymbol]
  · simp [liftedPotentialSymbol]
  · change conj ((-1/2 : ℂ)*leftBoundaryGram y j i) = (-1/2)*leftBoundaryGram y i j
    have h : conj (leftBoundaryGram y j i) = leftBoundaryGram y i j :=
      (leftBoundaryGram_isHermitian y).apply i j
    rw [map_mul,h,hHalf]

end PeriodicAcoustic.Class63
