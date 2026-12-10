import PeriodicAcoustic.Class56SquareSigns

/-! Exact polarization of the five literal positive squares, with the
physical axial multiplier acting on arbitrary value-space vectors. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class43 Class49 Class52

attribute [local instance] circleHaarMeasureSpace

private theorem literalAlpha_continuous : Continuous alpha := by
  simpa only [field_axial] using tensor.field_continuous 0 0

/-- The actual axial multiplier pairs as the sum of its five stencil
Gram pairings and the constant floor. -/
theorem inner_literalAxialMultiplier_eq_stencils (f g : CellL2) :
    inner ℂ f (axialProfileMultiplier alpha literalAlpha_continuous g) =
      (1/50:ℂ)*inner ℂ f g+∑ j : Fin 5, (((squareWeightNumerator j : ℝ)/200 : ℝ) : ℂ)*
        inner ℂ (stencilOperator (squareStencil j) f) (stencilOperator (squareStencil j) g) := by
  let M := axialProfileMultiplier alpha literalAlpha_continuous
  let B (j : Fin 5) := stencilOperator (squareStencil j)
  let a (x : Cell) := (1/50:ℂ)*inner ℂ (f x) (g x)
  let b (j : Fin 5) (x : Cell) := (((squareWeightNumerator j : ℝ)/200 : ℝ) : ℂ) *
    inner ℂ (B j f x) (B j g x)
  have ha : Integrable a := (L2.integrable_inner f g).const_mul _
  have hb (j : Fin 5) : Integrable (b j) := (L2.integrable_inner (B j f) (B j g)).const_mul _
  have hM : ∀ᵐ x ∂(volume : Measure Cell), M g x = (alpha x:ℂ)*g x :=
    fieldEntryCLM_ae (fun x _ _ => alpha x)
      (continuous_boundedField (fun _ _ => literalAlpha_continuous)) 0 0 g
  have hBf : ∀ᵐ x ∂(volume : Measure Cell), ∀ j : Fin 5,
      B j f x = stencilValue (squareStencil j) x*f x :=
    ae_all_iff.mpr (fun j => stencilOperator_ae (squareStencil j) f)
  have hBg : ∀ᵐ x ∂(volume : Measure Cell), ∀ j : Fin 5,
      B j g x = stencilValue (squareStencil j) x*g x :=
    ae_all_iff.mpr (fun j => stencilOperator_ae (squareStencil j) g)
  simp only [L2.inner_def]
  calc
    _ = ∫ x : Cell, a x+∑ j : Fin 5, b j x := by
      apply integral_congr_ae
      filter_upwards [hM,hBf,hBg] with x hx hf hg
      change inner ℂ (f x) (M g x) = a x+∑ j : Fin 5, b j x
      have hPair (j : Fin 5) :
          inner ℂ (B j f x) (B j g x) =
            (Complex.normSq (stencilValue (squareStencil j) x):ℂ)*inner ℂ (f x) (g x) := by
        rw [hf j,hg j,RCLike.inner_apply',RCLike.inner_apply',map_mul,
          Complex.normSq_eq_conj_mul_self]
        ring
      have hAx : inner ℂ (f x) ((alpha x:ℂ)*g x) = (alpha x:ℂ)*inner ℂ (f x) (g x) := by
        simp only [RCLike.inner_apply']
        ring
      rw [hx,hAx,alpha_eq_positive_stencil_squares]
      simp only [a,b,hPair,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,add_mul,Finset.sum_mul,
        mul_assoc]
    _ = _ := by
      rw [integral_add ha (integrable_finsetSum _ (fun j _ => hb j)),
        integral_finsetSum _ (fun j _ => hb j)]
      simp only [a,b,B,integral_const_mul]

end PeriodicAcoustic.Class56
