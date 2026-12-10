import PeriodicAcoustic.Class59TransverseStencil
import PeriodicAcoustic.Class56LiteralHarmonics
import PeriodicAcoustic.Class56BoundaryArithmetic

/-! Literal Gaussian-integer numerator data for the normalized Class 63
axial multiplication matrix, before any Fourier products. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class59

private def gaussianInteger (a b : ℤ) : GaussianRat := ⟨(a : ℚ),(b : ℚ)⟩

private theorem gaussianInteger_toComplex (a b : ℤ) :
    (gaussianInteger a b).toComplex = (a : ℂ)+(b : ℂ)*Complex.I := by
  apply Complex.ext <;>
    simp [gaussianInteger,GaussianRat.toComplex_eq,Complex.mul_re,Complex.mul_im]

private def averageNumerators : TransverseStencil :=
  [(0,gaussianInteger 330 0),(![1,0],gaussianInteger (-60) 0),
    (![-1,0],gaussianInteger (-60) 0),(![1,1],gaussianInteger (-5) 0),
    (![-1,-1],gaussianInteger (-5) 0)]

private def firstNumerators : TransverseStencil :=
  [(![1,0],gaussianInteger 30 0),(0,gaussianInteger (-15) 0),(![2,0],gaussianInteger (-15) 0),
    (![1,1],gaussianInteger 0 (-20)),(![0,1],gaussianInteger 0 10),(![2,1],gaussianInteger 0 10)]

private def secondNumerators : TransverseStencil := [(![0,1],gaussianInteger 98 0)]

/-- The transverse stencil of the source's integer numerators
200 times the axial harmonic of the original material. -/
def axialNumeratorStencil (d : ℤ) : TransverseStencil :=
  if d = 0 then averageNumerators
  else if d = 1 then firstNumerators
  else if d = -1 then stencilStar firstNumerators
  else if d = 2 then secondNumerators
  else if d = -2 then stencilStar secondNumerators
  else []

private theorem mFourier_pair (a b : ℤ) (y : Class43.TransverseCell) :
    mFourier (![a,b] : TransverseMode) y = fourier a (y 0)*fourier b (y 1) := by
  simp [mFourier,Fin.prod_univ_two,fourier_apply]

private theorem averageNumerators_eval (y : Class43.TransverseCell) :
    stencilEval averageNumerators y = (200 : ℂ)*(Class56.axialAverage y : ℂ) := by
  have h₀ : (fourier (-1) (y 0) : ℂ) = conj (fourier 1 (y 0)) := by rw [fourier_neg]
  have h₁ : (fourier (-1) (y 1) : ℂ) = conj (fourier 1 (y 1)) := by rw [fourier_neg]
  simp only [averageNumerators,stencilEval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    gaussianInteger_toComplex,mFourier_zero,ContinuousMap.one_apply,mFourier_pair,fourier_zero,
    h₀,h₁,mul_one,add_zero,Int.cast_zero,zero_mul,Class56.axialAverage]
  push_cast
  rw [Complex.re_eq_add_conj, Complex.re_eq_add_conj, map_mul]
  ring

private theorem firstNumerators_eval (y : Class43.TransverseCell) :
    stencilEval firstNumerators y = (200 : ℂ)*Class56.firstAxialHarmonic y := by
  have h₀ : Class56.firstAxialHarmonicTerms 0 = (![1,0],(3/20 : ℂ)) := rfl
  have h₁ : Class56.firstAxialHarmonicTerms 1 = (![0,0],(-3/40 : ℂ)) := rfl
  have h₂ : Class56.firstAxialHarmonicTerms 2 = (![2,0],(-3/40 : ℂ)) := rfl
  have h₃ : Class56.firstAxialHarmonicTerms 3 = (![1,1],-Complex.I/10) := rfl
  have h₄ : Class56.firstAxialHarmonicTerms 4 = (![0,1],Complex.I/20) := rfl
  have h₅ : Class56.firstAxialHarmonicTerms 5 = (![2,1],Complex.I/20) := rfl
  have hZero : (![0,0] : TransverseMode) = 0 := by
    funext i
    fin_cases i <;> rfl
  rw [Class56.firstAxialHarmonic_eq_finite_fourier,Fin.sum_univ_six,h₀,h₁,h₂,h₃,h₄,h₅,hZero]
  norm_num [firstNumerators,stencilEval,gaussianInteger_toComplex,
    mFourier_zero]
  ring

private theorem secondNumerators_eval (y : Class43.TransverseCell) :
    stencilEval secondNumerators y = (200 : ℂ)*Class56.secondAxialHarmonic y := by
  norm_num [secondNumerators,stencilEval,gaussianInteger_toComplex,
    mFourier_pair,fourier_zero,Class56.secondAxialHarmonic]
  ring

private theorem stencilEval_nil (y : Class43.TransverseCell) : stencilEval [] y = 0 := rfl

theorem axialNumeratorStencil_eval (d : ℤ) (y : Class43.TransverseCell) :
    stencilEval (axialNumeratorStencil d) y =
      (200 : ℂ)*Class37.axialSliceFourierCoeff Class49.alpha y d := by
  have h : conj (200 : ℂ) = (200 : ℂ) := map_ofNat _ _
  rw [Class56.axialSliceFourierCoeff_alpha_explicit]
  unfold axialNumeratorStencil
  split <;> try split <;> try split <;> try split <;> try split <;>
    simp_all [averageNumerators_eval,firstNumerators_eval,secondNumerators_eval,stencilEval_nil]

/-- The normalized axial matrix entry before the Schur and lift products.
Its denominator is 800 and both momentum numerators are Gaussian integers. -/
def normalizedAxialStencil (n m : ℤ) : TransverseStencil :=
  stencilScale (gaussianInteger (2*n+1) 1 * gaussianInteger (2*m+1) 1 *
    (QuadraticAlgebra.C (1/800 : ℚ))) (axialNumeratorStencil (n-m))

private theorem gaussianMomentumNumerator (n : ℤ) :
    (gaussianInteger (2*n+1) 1).toComplex = (2 : ℂ)*Class56.shiftedAxialMomentum n := by
  apply Complex.ext <;>
    norm_num [gaussianInteger,GaussianRat.toComplex_eq,Class56.shiftedAxialMomentum,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im,
      Complex.normSq_apply]
  ring

theorem normalizedAxialStencil_eval (n m : ℤ) (y : Class43.TransverseCell) :
    stencilEval (normalizedAxialStencil n m) y =
      Class56.shiftedAxialMomentum n*Class56.shiftedAxialMomentum m*
        Class37.axialSliceFourierCoeff Class49.alpha y (n-m) := by
  simp only [normalizedAxialStencil,stencilEval_scale,map_mul,gaussianMomentumNumerator,
    GaussianRat.toComplex_real,axialNumeratorStencil_eval]
  push_cast
  ring

end PeriodicAcoustic.Class63
