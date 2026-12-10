import PeriodicAcoustic.Class63PhysicalBankFourier

/-! The literal physical centered material acts by the finite stencil
used in the eight-row Hermitian lift. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class63

open Class56 Class59

attribute [local instance] circleHaarMeasureSpace

private theorem transverseStencilAction_flatten {k : ℕ} (f : Fin k → TransverseStencil)
    (v : TransverseMode → ℂ) (m : TransverseMode) :
    transverseStencilAction (List.ofFn f).flatten v m = ∑ i, transverseStencilAction (f i) v m := by
  induction k with
  | zero => simp [transverseStencilAction]
  | succ k ih => rw [List.ofFn_succ,List.flatten_cons,transverseStencilAction_append,ih,Fin.sum_univ_succ]

theorem centeredCoreStencil_action (i j : Fin 4) (v : TransverseMode → ℂ) (m : TransverseMode) :
    transverseStencilAction (centeredCoreStencil i j) v m =
      transverseStencilAction (normalizedAxialStencil (coreAxialLabel i) (coreAxialLabel j)) v m+
        (Complex.I/2:ℂ)*(∑ t : Fin 4, ((tailSign t*(tailWeight t)⁻¹:ℚ):ℂ)*
          transverseStencilAction (stencilMul (leftBoundaryStencil i t) (rightBoundaryStencil t j)) v m) := by
  change transverseStencilAction (normalizedAxialStencil (coreAxialLabel i) (coreAxialLabel j) ++
    stencilScale ⟨0,1/2⟩ (List.ofFn (fun t : Fin 4 => stencilScale
      (QuadraticAlgebra.C (tailSign t*(tailWeight t)⁻¹))
      (stencilMul (leftBoundaryStencil i t) (rightBoundaryStencil t j)))).flatten) v m = _
  have hI : GaussianRat.toComplex ⟨0,1/2⟩ = Complex.I/2 := by
    apply Complex.ext <;> norm_num [GaussianRat.toComplex_eq,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  simp only [transverseStencilAction_append,transverseStencilAction_scale,hI,transverseStencilAction_flatten,
    GaussianRat.toComplex_real]

theorem coreFourierRows_centeredMaterial (u : formGraph 0) (i : Fin 4) (m : TransverseMode) :
    coreFourierRows (coreAxialBank (formGraphValue 0 u)+centeredValueCorrection u) i m =
      ∑ j, transverseStencilAction (centeredCoreStencil i j) (coreFourierRows (formGraphValue 0 u) j) m := by
  simp only [map_add,PiLp.add_apply,lp.coeFn_add,Pi.add_apply,coreFourierRows_coreBank,
    centeredCoreStencil_action,Finset.sum_add_distrib]
  congr 1
  have hBank (t : Fin 4) :
      (boundaryFourierRows (tailTraceInvSqrt (tailBoundarySign (tailTraceInvSqrt
        (rightBoundaryBank (formGraphValue 0 u))))) t : TransverseMode → ℂ) =
      fun k => ((tailSign t*(tailWeight t)⁻¹:ℚ):ℂ)*∑ j,
        transverseStencilAction (rightBoundaryStencil t j) (coreFourierRows (formGraphValue 0 u) j) k := by
    funext k
    rw [boundaryFourierRows_signedInverse,boundaryFourierRows_rightBank]
  simp only [centeredValueCorrection,normalizedRightBoundary,ContinuousLinearMap.comp_apply,
    map_smul,PiLp.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,coreFourierRows_leftBank]
  simp_rw [hBank,transverseStencilAction_mul_input,transverseStencilAction_sum_input,← transverseStencilAction_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

end PeriodicAcoustic.Class63
