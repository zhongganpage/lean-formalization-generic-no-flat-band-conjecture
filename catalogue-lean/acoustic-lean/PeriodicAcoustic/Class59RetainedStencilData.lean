import PeriodicAcoustic.Class59RetainedSignedMatrix
import PeriodicAcoustic.Class59TransverseStencil

/-! Executable Gaussian-rational data for each entry of the retained
signed matrix. -/

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

private def realG (x : ℚ) : GaussianRat := ⟨x,0⟩

private theorem realG_toComplex (x : ℚ) : GaussianRat.toComplex (realG x) = (x : ℂ) :=
  GaussianRat.toComplex_real x

private abbrev horizontalMode : TransverseMode := ![1,0]
private abbrev diagonalMode : TransverseMode := ![1,1]
private abbrev verticalMode : TransverseMode := ![0,1]

private def lossStencil (q : TransverseMode) : TransverseStencil :=
  [(0,1),(q,realG (-1/2)),(-q,realG (-1/2))]

private def averageStencil : TransverseStencil :=
  stencilConstant 1 ++ stencilScale (realG (3/5)) (lossStencil horizontalMode) ++
    stencilScale (realG (1/20)) (lossStencil diagonalMode)

private def baselineStencil : TransverseStencil :=
  stencilConstant (realG (1/50)) ++ stencilScale (realG (1/10)) (lossStencil horizontalMode) ++
    stencilScale (realG (1/20)) (lossStencil diagonalMode)

private def firstStencil : TransverseStencil :=
  stencilMul (lossStencil horizontalMode) [(horizontalMode,realG (3/20)),(diagonalMode,⟨0,-1/10⟩)]

private def secondStencil : TransverseStencil := [(verticalMode,realG (49/100))]

private def axialHarmonicStencil (r : ℤ) : TransverseStencil :=
  if r = 0 then averageStencil
  else if r = 1 then firstStencil
  else if r = -1 then stencilStar firstStencil
  else if r = 2 then secondStencil
  else if r = -2 then stencilStar secondStencil
  else []

private def rationalMomentum (n : ℤ) : ℚ := (n : ℚ)+1/2
private def rationalSign (n : ℤ) : ℚ := if 0 ≤ n then 1 else -1

def signedMomentumGaussian (n m : ℤ) : GaussianRat :=
  if rationalSign m = rationalSign n then realG (rationalSign n*(rationalMomentum n+rationalMomentum m))
  else ⟨0,rationalSign n*((7/10)^2-rationalMomentum n*rationalMomentum m)/(7/10)⟩

private def squareCoeffStencil (a : Fin 3) : TransverseStencil :=
  ![stencilConstant (realG (49/100)),stencilScale (realG (3/20)) (lossStencil horizontalMode),
    stencilScale (realG (1/10)) (lossStencil horizontalMode)] a

private def squarePhaseStencil (a : Fin 3) : TransverseStencil :=
  ![[(verticalMode,1)],[(horizontalMode,1)],[(diagonalMode,⟨0,-1⟩)]] a

private def squarePhaseOnSideStencil (a : Fin 3) (s : Bool) : TransverseStencil :=
  if s then stencilStar (squarePhaseStencil a) else squarePhaseStencil a

private def squareRowStencil (a : Fin 3) (out i : RetainedRow) : TransverseStencil :=
  if i = out then stencilConstant 1
  else if i.2 = out.2 ∧ i.1 ≠ 0 ∧ i.1.val+retainedSquareDegree a = out.1.val then
    squarePhaseOnSideStencil a out.2
  else []

private def squareWeightStencil (a : Fin 3) (out : RetainedRow) : TransverseStencil :=
  if out.1 = 0 then []
  else stencilScale (realG (2*((out.1.val : ℚ)+1/2-(retainedSquareDegree a : ℚ)/2)))
    (squareCoeffStencil a)

private def squareGramStencil (a : Fin 3) (out i j : RetainedRow) : TransverseStencil :=
  stencilMul (stencilMul (squareWeightStencil a out) (stencilStar (squareRowStencil a out i)))
    (squareRowStencil a out j)

private def diagonalEntryStencil (i j : RetainedRow) : TransverseStencil :=
  if i = j then
    if i.1 = 0 then averageStencil
    else stencilScale (realG (2*((i.1.val : ℚ)+1/2))) baselineStencil
  else []

private def centerEntryStencil (i j : RetainedRow) : TransverseStencil :=
  if i ≠ j ∧ (i.1 = 0 ∨ j.1 = 0) then
    stencilScale (signedMomentumGaussian (retainedLabel i) (retainedLabel j))
      (axialHarmonicStencil (retainedLabel i-retainedLabel j))
  else []

/-- Per-entry stencil of the complete retained eight-row matrix. -/
def retainedSignedStencil (i j : RetainedRow) : TransverseStencil :=
  diagonalEntryStencil i j ++
    (List.ofFn (fun a : Fin 3 => (List.ofFn (fun r : Fin 4 =>
      squareGramStencil a (r,false) i j ++ squareGramStencil a (r,true) i j)).flatten)).flatten ++
    centerEntryStencil i j

def retainedSignedCoefficient (q : TransverseMode) (i j : RetainedRow) : GaussianRat :=
  stencilCoefficient (retainedSignedStencil i j) q

def retainedTransverseSupport : Finset TransverseMode :=
  insert 0 ((Finset.univ.image resonantShift) ∪ (Finset.univ.image fun i => -resonantShift i))

set_option maxHeartbeats 500000 in
theorem retainedSignedStencil_support (i j : RetainedRow) (z : TransverseMode × GaussianRat)
    (hz : z ∈ retainedSignedStencil i j) : z.1 ∈ retainedTransverseSupport := by
  have h : ∀ i j : RetainedRow,
      (retainedSignedStencil i j).all (fun p => decide (p.1 ∈ retainedTransverseSupport)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h i j) z hz)

private theorem mFourier_pair (a b : ℤ) (y : Class43.TransverseCell) :
    mFourier (![a,b] : TransverseMode) y = fourier a (y 0)*fourier b (y 1) := by
  simp [mFourier,Fin.prod_univ_two,fourier_apply]

private theorem eval_emptyStencil (y : Class43.TransverseCell) : stencilEval [] y = 0 := rfl

private theorem eval_lossStencil (q : TransverseMode) (y : Class43.TransverseCell) :
    stencilEval (lossStencil q) y = ((1-(mFourier q y).re : ℝ) : ℂ) := by
  apply Complex.ext <;>
    norm_num [lossStencil,stencilEval,mFourier_zero,mFourier_neg,realG_toComplex,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

private theorem eval_horizontalLoss (y : Class43.TransverseCell) :
    stencilEval (lossStencil horizontalMode) y = (axialCosineLoss y : ℂ) := by
  rw [eval_lossStencil,mFourier_pair]
  simp [axialCosineLoss]

private theorem eval_diagonalLoss (y : Class43.TransverseCell) :
    stencilEval (lossStencil diagonalMode) y = (diagonalCosineLoss y : ℂ) := by
  rw [eval_lossStencil,mFourier_pair]
  rfl

private theorem eval_averageStencil (y : Class43.TransverseCell) :
    stencilEval averageStencil y = (Class56.axialAverage y : ℂ) := by
  simp [averageStencil,eval_horizontalLoss,eval_diagonalLoss,realG_toComplex,Class56.axialAverage,
    axialCosineLoss,diagonalCosineLoss,add_assoc]

private theorem eval_baselineStencil (y : Class43.TransverseCell) :
    stencilEval baselineStencil y = (signedBaseline y : ℂ) := by
  simp [baselineStencil,eval_horizontalLoss,eval_diagonalLoss,realG_toComplex,signedBaseline,add_assoc]

private theorem eval_firstStencil (y : Class43.TransverseCell) :
    stencilEval firstStencil y = Class56.firstAxialHarmonic y := by
  rw [firstStencil,stencilEval_mul,eval_horizontalLoss]
  have hI : GaussianRat.toComplex ⟨0,-1/10⟩ = -Complex.I/10 := by
    apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  simp only [stencilEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mFourier_pair,
    realG_toComplex,hI,fourier_zero,mul_one,Class56.firstAxialHarmonic,axialCosineLoss]
  push_cast
  ring

private theorem eval_secondStencil (y : Class43.TransverseCell) :
    stencilEval secondStencil y = Class56.secondAxialHarmonic y := by
  simp [secondStencil,stencilEval,mFourier_pair,realG_toComplex,Class56.secondAxialHarmonic]

private theorem eval_axialHarmonicStencil (r : ℤ) (y : Class43.TransverseCell) :
    stencilEval (axialHarmonicStencil r) y = Class37.axialSliceFourierCoeff Class49.alpha y r := by
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  unfold axialHarmonicStencil
  split <;> try split <;> try split <;> try split <;> try split <;>
    simp_all [eval_averageStencil,eval_firstStencil,eval_secondStencil,eval_emptyStencil]

private theorem toComplex_signedMomentumGaussian (n m : ℤ) :
    GaussianRat.toComplex (signedMomentumGaussian n m) = signedMomentumFactor n m := by
  have hSign (n : ℤ) : (rationalSign n : ℝ) = axialSign n := by
    unfold rationalSign axialSign
    split <;> norm_num
  have hMomentum (n : ℤ) : (rationalMomentum n : ℝ) = axialMomentumReal n := by
    simp [rationalMomentum,axialMomentumReal]
  unfold signedMomentumGaussian
  split
  · rename_i hs
    have he : axialSign m = axialSign n := by rw [← hSign n,← hSign m]; exact_mod_cast hs
    rw [realG_toComplex,signedMomentumFactor_same_sign n m he]
    apply congrArg Complex.ofReal
    push_cast
    rw [hSign,hMomentum,hMomentum]
  · rename_i hs
    have he : axialSign m = -axialSign n := by
      by_cases hn : 0 ≤ n <;> by_cases hm : 0 ≤ m <;>
        simp [rationalSign,axialSign,hm,hn] at hs ⊢
    rw [signedMomentumFactor_opposite_sign n m he]
    apply Complex.ext
    · simp only [GaussianRat.toComplex_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_self,Rat.cast_zero]
    · simp only [GaussianRat.toComplex_eq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero]
      push_cast
      rw [hSign,hMomentum,hMomentum]
      norm_num [theta]

private theorem eval_squareCoeff (a : Fin 3) (y : Class43.TransverseCell) :
    stencilEval (squareCoeffStencil a) y = (retainedSquareCoeff a y : ℂ) := by
  fin_cases a <;> simp [squareCoeffStencil,retainedSquareCoeff,eval_horizontalLoss,realG_toComplex]

private theorem eval_squarePhase (a : Fin 3) (y : Class43.TransverseCell) :
    stencilEval (squarePhaseStencil a) y = retainedSquarePhase a y := by
  have hI : GaussianRat.toComplex ⟨0,-1⟩ = -Complex.I := by
    apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq]
  fin_cases a <;> simp [squarePhaseStencil,retainedSquarePhase,stencilEval,mFourier_pair,hI]

private theorem eval_squarePhaseOnSide (a : Fin 3) (s : Bool) (y : Class43.TransverseCell) :
    stencilEval (squarePhaseOnSideStencil a s) y = retainedSquarePhaseOnSide a s y := by
  cases s <;> simp [squarePhaseOnSideStencil,retainedSquarePhaseOnSide,eval_squarePhase]

private theorem eval_squareRow (a : Fin 3) (out i : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (squareRowStencil a out i) y = retainedSquareRow a out y i := by
  unfold squareRowStencil retainedSquareRow
  split
  · simp
  · split
    · exact eval_squarePhaseOnSide a out.2 y
    · exact eval_emptyStencil y

private theorem eval_squareWeight (a : Fin 3) (out : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (squareWeightStencil a out) y = (retainedSquareWeight a out y : ℂ) := by
  unfold squareWeightStencil retainedSquareWeight
  split
  · simp [stencilEval]
  · simp only [stencilEval_scale,eval_squareCoeff,realG_toComplex]
    push_cast
    ring

private theorem eval_squareGram (a : Fin 3) (out i j : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (squareGramStencil a out i j) y = retainedSquareGram a out y i j := by
  simp [squareGramStencil,eval_squareRow,eval_squareWeight,retainedSquareGram]

private theorem eval_diagonalEntry (i j : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (diagonalEntryStencil i j) y =
      Matrix.diagonal (fun i => (retainedDiagonal y i : ℂ)) i j := by
  unfold diagonalEntryStencil Matrix.diagonal retainedDiagonal
  split
  · split
    · simp_all [eval_averageStencil]
    · simp_all [stencilEval_scale,realG_toComplex,eval_baselineStencil]
  · simp_all [stencilEval]

private theorem eval_centerEntry (i j : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (centerEntryStencil i j) y = retainedCenterEntries y i j := by
  unfold centerEntryStencil retainedCenterEntries
  split
  · simp [eval_axialHarmonicStencil,toComplex_signedMomentumGaussian]
  · simp [stencilEval]

private theorem eval_flatten_ofFn {k : ℕ} (F : Fin k → TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (List.ofFn F).flatten y = ∑ i, stencilEval (F i) y := by
  induction k with
  | zero => simp [stencilEval]
  | succ k ih => rw [List.ofFn_succ,List.flatten_cons,stencilEval_append,ih,Fin.sum_univ_succ]

theorem retainedSignedStencil_eval (i j : RetainedRow) (y : Class43.TransverseCell) :
    stencilEval (retainedSignedStencil i j) y = retainedSignedMatrix y i j := by
  simp only [retainedSignedStencil,stencilEval_append,eval_flatten_ofFn,eval_squareGram,
    eval_diagonalEntry,eval_centerEntry,retainedSignedMatrix,Matrix.add_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,Fintype.sum_bool]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => add_comm _ _))

/-- The physical retained matrix has exactly these finite rational Fourier entries. -/
theorem retainedSignedMatrix_eq_fourier (i j : RetainedRow) (y : Class43.TransverseCell) :
    retainedSignedMatrix y i j =
      ∑ q ∈ retainedTransverseSupport, GaussianRat.toComplex (retainedSignedCoefficient q i j)*mFourier q y := by
  rw [← retainedSignedStencil_eval]
  exact stencilEval_eq_finset_sum _ _ (retainedSignedStencil_support i j) y

end PeriodicAcoustic.Class59
