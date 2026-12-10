import PeriodicAcoustic.Class63RowFiniteLiftQuadratic
import PeriodicAcoustic.Class63LiteralSectionGain
import PeriodicAcoustic.Class63FiniteUniformGain

/-! A positive half-dimensional finite lift at any source phase gives
a uniform inverse floor and a strict finite return-gain bound. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

private def negCenteredEquivForRow {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (M : H ≃L[ℂ] H) : H ≃L[ℂ] H where
  toLinearEquiv :=
    { toFun := fun x => -M x
      invFun := fun y => -M.symm y
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_add' := fun x y => by simp [add_comm]
      map_smul' := fun c x => by simp }
  continuous_toFun := M.continuous.neg
  continuous_invFun := M.symm.continuous.neg

private theorem positiveLiftForRow_copyTrial (S : Finset TransverseIndex) (r : WindowRow) (e : ℝ)
    (P₀ : Submodule ℂ (FiniteLiftRows S)) (δ : ℝ)
    (hDim : Module.finrank ℂ P₀ = Module.finrank ℂ (FiniteCoreRows S))
    (hPositive : ∀ u : P₀, δ*‖u.val‖^2 ≤ (inner ℂ u.val (finiteLiftOperator S r e u.val)).re) :
    ∃ P : Submodule ℂ (FiniteCoreRows S × FiniteCoreRows S),
      Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
      ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
        -2*(inner ℂ u.val.2 (finiteCenteredCoreForRow S r e u.val.1)).re -
          (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2) := by
  let E := finiteLiftCopyEquiv S
  let L := E.toLinearMap.comp P₀.subtype
  have hInj : Function.Injective L := E.injective.comp Subtype.val_injective
  refine ⟨L.range,(LinearMap.finrank_range_of_inj hInj).trans hDim,?_⟩
  intro u
  obtain ⟨v,hv⟩ := LinearMap.mem_range.mp u.prop
  rw [← hv]
  have hL : (literalFiniteLeft S).adjoint =
      literalLeftOperator.adjoint.comp (finiteRowsInsertIsometry S).toContinuousLinearMap := by
    simp only [literalFiniteLeft,finiteRowsSection,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  change δ*(‖finiteLiftCopy S v.val false‖^2+‖finiteLiftCopy S v.val true‖^2) ≤ _
  rw [← finiteLiftCopy_norm_sq_add]
  have h := hPositive v
  rw [finiteLiftOperatorForRow_re_inner] at h
  rw [hL]
  exact h

theorem exists_literalSectionForRow_equiv_of_positiveLift (S : Finset TransverseIndex)
    (r : WindowRow) (e : ℝ) (P₀ : Submodule ℂ (FiniteLiftRows S)) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ P₀ = Module.finrank ℂ (FiniteCoreRows S))
    (hPositive : ∀ u : P₀, δ*‖u.val‖^2 ≤ (inner ℂ u.val (finiteLiftOperator S r e u.val)).re) :
    ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
      M.toContinuousLinearMap = finiteCenteredCoreForRow S r e ∧
      (∀ x, δ*‖x‖ ≤ ‖M x‖) ∧
      ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤
        strictGainFactor δ (1+‖literalRightOperator‖) := by
  obtain ⟨P,hPD,hPP⟩ := positiveLiftForRow_copyTrial S r e P₀ δ hDim hPositive
  let A := finiteCenteredCoreForRow S r e
  let b := 1+‖literalRightOperator‖
  have hb : 0 < b := by dsimp [b]; positivity
  have hPos (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 ((-A) u.val.1)).re := by
    have h := (hPP u).trans (sub_le_self _ (by positivity))
    simpa only [A,neg_apply,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using h
  have hFloor (x : FiniteCoreRows S) : δ*‖x‖ ≤ ‖A x‖ := by
    simpa only [neg_apply,norm_neg] using norm_lower_of_positiveLiftSubspace (-A) P δ hδ hPD hPos x
  obtain ⟨M,hM,_⟩ := exists_finiteSectionEquiv_of_norm_floor A δ hδ hFloor
  let N := negCenteredEquivForRow M
  have hMA (x : FiniteCoreRows S) : M x = A x :=
    congrArg (fun F : FiniteCoreRows S →L[ℂ] FiniteCoreRows S => F x) hM
  have hN (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (N u.val.1)).re -
        (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2) := by
    change _ ≤ 2*(inner ℂ u.val.2 (-M u.val.1)).re - _
    simpa only [hMA,A,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using hPP u
  have hR : ‖literalFiniteRight S‖ ≤ b :=
    (norm_literalFiniteRight_le S).trans (le_add_of_nonneg_left zero_le_one)
  have hBound := norm_centeredReturnGain_le_strictGainFactor N
    (literalFiniteLeft S) (literalFiniteRight S) P δ b hδ hb hR hPD hN
  have hReturn : centeredReturnGain N (literalFiniteLeft S) (literalFiniteRight S) =
      -(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S)) := by
    apply ContinuousLinearMap.ext
    intro x
    change literalFiniteRight S (-(M.symm (literalFiniteLeft S x))) =
      -(literalFiniteRight S (M.symm (literalFiniteLeft S x)))
    exact map_neg (literalFiniteRight S) _
  refine ⟨M,hM,fun x => ?_,?_⟩
  · rw [hMA]
    exact hFloor x
  · simpa only [hReturn,norm_neg] using hBound

end PeriodicAcoustic.Class63
