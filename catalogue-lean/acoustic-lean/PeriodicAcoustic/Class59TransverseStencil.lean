import PeriodicAcoustic.Class59ResonantGeometry
import PeriodicAcoustic.RationalComplexFourier
import PeriodicAcoustic.Class43StationaryBottom

/-! Finite Gaussian-rational transverse Fourier stencils and their exact
physical evaluation. -/

open UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class59

abbrev TransverseStencil := List (TransverseMode × GaussianRat)

def stencilConstant (z : GaussianRat) : TransverseStencil := [(0,z)]

def stencilScale (z : GaussianRat) (L : TransverseStencil) : TransverseStencil :=
  L.map fun p => (p.1,z*p.2)

def stencilStar (L : TransverseStencil) : TransverseStencil :=
  L.map fun p => (-p.1,star p.2)

def stencilMul (L R : TransverseStencil) : TransverseStencil :=
  L.flatMap fun p => R.map fun q => (p.1+q.1,p.2*q.2)

def stencilCoefficient (L : TransverseStencil) (q : TransverseMode) : GaussianRat :=
  (L.map fun p => if p.1 = q then p.2 else 0).sum

noncomputable def stencilEval (L : TransverseStencil) (y : Class43.TransverseCell) : ℂ :=
  (L.map fun p => GaussianRat.toComplex p.2*mFourier p.1 y).sum

@[simp] theorem stencilEval_constant (z : GaussianRat) (y : Class43.TransverseCell) :
    stencilEval (stencilConstant z) y = GaussianRat.toComplex z := by
  simp [stencilEval,stencilConstant,mFourier_zero]

@[simp] theorem stencilEval_append (L R : TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (L++R) y = stencilEval L y+stencilEval R y := by
  simp [stencilEval]

@[simp] theorem stencilEval_scale (z : GaussianRat) (L : TransverseStencil)
    (y : Class43.TransverseCell) :
    stencilEval (stencilScale z L) y = GaussianRat.toComplex z*stencilEval L y := by
  induction L with
  | nil => simp [stencilScale,stencilEval]
  | cons p L ih =>
    simp only [stencilScale,stencilEval,List.map_cons,List.sum_cons] at *
    rw [ih,map_mul,mul_add,mul_assoc]

@[simp] theorem stencilEval_star (L : TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (stencilStar L) y = conj (stencilEval L y) := by
  induction L with
  | nil => simp [stencilStar,stencilEval]
  | cons p L ih =>
    simp only [stencilStar,stencilEval,List.map_cons,List.sum_cons,map_add,map_mul,
      GaussianRat.toComplex_star,mFourier_neg] at *
    rw [ih]

@[simp] theorem stencilEval_mul (L R : TransverseStencil) (y : Class43.TransverseCell) :
    stencilEval (stencilMul L R) y = stencilEval L y*stencilEval R y := by
  induction L with
  | nil => simp [stencilMul,stencilEval]
  | cons p L ih =>
    have hp : stencilEval (R.map fun q => (p.1+q.1,p.2*q.2)) y =
        (GaussianRat.toComplex p.2*mFourier p.1 y)*stencilEval R y := by
      clear ih
      induction R with
      | nil => simp [stencilEval]
      | cons q R hr =>
        simp only [stencilEval,List.map_cons,List.sum_cons] at *
        simp only [hr,map_mul,mFourier_add,mul_add]
        ring
    change stencilEval ((R.map fun q => (p.1+q.1,p.2*q.2)) ++ stencilMul L R) y = _
    rw [stencilEval_append,hp,ih]
    simp only [stencilEval,List.map_cons,List.sum_cons,add_mul]

theorem stencilEval_eq_finset_sum (L : TransverseStencil) (F : Finset TransverseMode)
    (hF : ∀ p ∈ L, p.1 ∈ F) (y : Class43.TransverseCell) :
    stencilEval L y = ∑ q ∈ F, GaussianRat.toComplex (stencilCoefficient L q)*mFourier q y := by
  classical
  induction L with
  | nil => simp [stencilEval,stencilCoefficient]
  | cons p L ih =>
    have hp := hF p List.mem_cons_self
    have hL : ∀ q ∈ L, q.1 ∈ F := fun q hq => hF q (List.mem_cons.mpr (Or.inr hq))
    simp only [stencilEval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih hL]
    simp only [stencilCoefficient,List.map_cons,List.sum_cons,map_add,add_mul,
      Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_eq_single_of_mem p.1 hp ?_ |>.trans ?_
    · intro q _ hq
      simp [Ne.symm hq]
    · simp

end PeriodicAcoustic.Class59
