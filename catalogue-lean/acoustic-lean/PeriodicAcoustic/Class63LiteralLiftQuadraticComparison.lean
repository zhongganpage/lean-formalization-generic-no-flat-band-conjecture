import PeriodicAcoustic.Class63FiniteLiftQuadratic
import PeriodicAcoustic.Class63LiteralSectionGain

/-! Express the literal lift in its two finite-section copy coordinates. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

theorem finiteLiftOperator_signedSectionQuadratic
    (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ) (z : FiniteLiftRows S) :
    let xy := finiteLiftCopyEquiv S z
    (inner ℂ z (finiteLiftOperator S (windowRow i) e z)).re =
      2*(inner ℂ xy.2 ((-finiteCenteredCore S i e) xy.1)).re -
        (1/2 : ℝ)*(‖literalFiniteRight S xy.1‖^2+‖(literalFiniteLeft S).adjoint xy.2‖^2) := by
  intro xy
  have hx : xy.1 = finiteLiftCopy S z false := rfl
  have hy : xy.2 = finiteLiftCopy S z true := rfl
  have hR (x : FiniteCoreRows S) :
      literalFiniteRight S x = literalRightOperator (finiteRowsInsert S x) := rfl
  have hL (y : FiniteCoreRows S) :
      (literalFiniteLeft S).adjoint y = literalLeftOperator.adjoint (finiteRowsInsert S y) := by
    simp only [literalFiniteLeft,ContinuousLinearMap.adjoint_comp,finiteRowsSection,
      ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply]
    rfl
  rw [hx,hy,hR,hL]
  simpa only [_root_.neg_apply,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using
    finiteLiftOperator_re_inner S i e z

end PeriodicAcoustic.Class63
