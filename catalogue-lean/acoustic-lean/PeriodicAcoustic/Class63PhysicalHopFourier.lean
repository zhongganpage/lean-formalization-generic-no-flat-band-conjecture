import PeriodicAcoustic.Class63PhysicalCoreFourier
import PeriodicAcoustic.Class38ConstantRowShellTail

/-! The bounded physical axial hops act by the literal finite transverse
stencils on every physical Fourier row. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class37 Class38 Class43 Class56 Class59

attribute [local instance] circleHaarMeasureSpace

private theorem transverseSectorForcing_of_mode (r : ℤ) (m : TransverseMode) :
    transverseSectorForcing r (mFourierBasis (d := Fin 3) (Fin.cons r m)) =
      mFourierBasis (d := Fin 2) m := by
  apply (mFourierBasis (d := Fin 2)).repr.injective
  apply lp.ext
  funext q
  have hc : mFourierCoeff (transverseSectorForcing r (mFourierBasis (d := Fin 3) (Fin.cons r m))) q =
      mFourierCoeff (mFourierBasis (d := Fin 3) (Fin.cons r m)) (Fin.cons r q) := by
    have hc := transverseSectorForcing_coeff r (mFourierBasis (d := Fin 3) (Fin.cons r m))
      (Fin.cons r q) rfl
    simpa only [Fin.cons_succ] using hc
  rw [mFourierBasis_repr,hc,← mFourierBasis_repr,
    HilbertBasis.repr_self,HilbertBasis.repr_self,lp.single_apply,lp.single_apply,Pi.single_apply,Pi.single_apply]
  have h : (Fin.cons r m : Index) = (Fin.cons r q : Index) ↔ m = q := by
    constructor
    · intro he
      simpa only [Fin.cons_succ] using congrArg (fun n : Index => fun j : Fin 2 => n j.succ) he
    · intro he
      rw [he]
  by_cases hm : m = q
  · subst q
    simp
  · have hn := fun he => hm (h.mp he)
    simp [Ne.symm hm,Ne.symm hn]

private theorem integrable_transverse_mode_product (m : TransverseMode) (f : Class35.TransverseL2) :
    Integrable fun y => mFourier (-m) y * f y := by
  apply (L2.integrable_inner (𝕜 := ℂ) (mFourierBasis (d := Fin 2) m) f).congr
  filter_upwards [coeFn_mFourierLp 2 m] with y hy
  have h : (mFourierBasis (d := Fin 2) m) y = mFourier m y := by
    simpa only [coe_mFourierBasis] using hy
  change inner ℂ ((mFourierBasis (d := Fin 2) m) y) (f y) = _
  rw [h]
  simp only [RCLike.inner_apply,mFourier_neg,mul_comm]

private theorem stencilEval_pair_integral (L : TransverseStencil) (m : TransverseMode) (f : Class35.TransverseL2) :
    Integrable (fun y => stencilEval L y*(conj (mFourier m y)*f y)) ∧
      (∫ y, stencilEval L y*(conj (mFourier m y)*f y)) =
        (L.map fun p => p.2.toComplex*mFourierCoeff f (m-p.1)).sum := by
  induction L with
  | nil => simp [stencilEval]
  | cons p L ih =>
    have hTerm (y : TransverseCell) :
        (p.2.toComplex*mFourier p.1 y)*(conj (mFourier m y)*f y) =
          p.2.toComplex*(mFourier (-(m-p.1)) y*f y) := by
      rw [show -(m-p.1) = p.1+(-m) by abel,mFourier_add,mFourier_neg]
      ring
    have hI : Integrable (fun y => (p.2.toComplex*mFourier p.1 y)*(conj (mFourier m y)*f y)) := by
      simp_rw [hTerm]
      exact (integrable_transverse_mode_product (m-p.1) f).const_mul _
    change Integrable (fun y => (p.2.toComplex*mFourier p.1 y+stencilEval L y)*(conj (mFourier m y)*f y)) ∧
      (∫ y, (p.2.toComplex*mFourier p.1 y+stencilEval L y)*(conj (mFourier m y)*f y)) =
        p.2.toComplex*mFourierCoeff f (m-p.1)+_ 
    simp_rw [add_mul]
    refine ⟨hI.add ih.1,?_⟩
    rw [integral_add hI ih.1,ih.2]
    congr 1
    simp_rw [hTerm]
    rw [integral_const_mul,mFourierCoeff]
    simp only [smul_eq_mul]

/-- The actual bounded hop, expressed in the output row and transverse
Fourier mode, uses the exact source Gaussian stencil. -/
theorem normalizedReferenceHop_fourier_stencil (r s : ℤ) (m : TransverseMode) (f : CellL2) :
    mFourierCoeff (normalizedReferenceHop r s f) (Fin.cons r m) =
      ((normalizedAxialStencil r s).map fun p =>
        p.2.toComplex*mFourierCoeff f (Fin.cons s (m-p.1))).sum := by
  rw [← mFourierBasis_repr,HilbertBasis.repr_apply_apply,normalizedReferenceHop_pair_eq_symbol,
    transverseSectorForcing_of_mode]
  have hSym (y : TransverseCell) : axialSymbol r s y = stencilEval (normalizedAxialStencil r s) y :=
    (normalizedAxialStencil_eval r s y).symm
  simp_rw [hSym]
  calc
    _ = ∫ y : TransverseCell, stencilEval (normalizedAxialStencil r s) y*
        (conj (mFourier m y)*transverseSectorForcing s f y) := by
      apply integral_congr_ae
      filter_upwards [coeFn_mFourierLp 2 m] with y hy
      have hb : (mFourierBasis (d := Fin 2) m) y = mFourier m y := by
        simpa only [coe_mFourierBasis] using hy
      rw [hb]
    _ = _ := by
      rw [(stencilEval_pair_integral (normalizedAxialStencil r s) m (transverseSectorForcing s f)).2]
      have hc (q : TransverseMode) : mFourierCoeff (transverseSectorForcing s f) q =
          mFourierCoeff f (Fin.cons s q) := by
        have hc := transverseSectorForcing_coeff s f (Fin.cons s q) rfl
        simpa only [Fin.cons_succ] using hc
      simp_rw [hc]

end PeriodicAcoustic.Class63
