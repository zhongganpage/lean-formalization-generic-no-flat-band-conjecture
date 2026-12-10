import PeriodicAcoustic.Class63LiteralSectionLimit
import PeriodicAcoustic.Class63FiniteUniformGain

/-! A uniform positive gap of the source-signed lift gives an inverse
and a strict gain for all centered sections and for the physical limit. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

open Class59

private def negCenteredEquiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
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

theorem exists_literalSection_equiv_of_positiveLift (S : Finset TransverseIndex) (i : Fin 7) (e : ℝ)
    (P : Submodule ℂ (FiniteCoreRows S × FiniteCoreRows S)) (δ : ℝ) (hδ : 0 < δ)
    (hDim : Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S))
    (hPositive : ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      -2*(inner ℂ u.val.2 (finiteCenteredCore S i e u.val.1)).re -
        (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2)) :
    ∃ M : FiniteCoreRows S ≃L[ℂ] FiniteCoreRows S,
      M.toContinuousLinearMap = finiteCenteredCore S i e ∧
      (∀ x, δ*‖x‖ ≤ ‖M x‖) ∧
      ‖(literalFiniteRight S).comp (M.symm.toContinuousLinearMap.comp (literalFiniteLeft S))‖ ≤
        strictGainFactor δ (1+‖literalRightOperator‖) := by
  let A := finiteCenteredCore S i e
  let b := 1+‖literalRightOperator‖
  have hb : 0 < b := by dsimp [b]; positivity
  have hPos (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 ((-A) u.val.1)).re := by
    have h := (hPositive u).trans (sub_le_self _ (by positivity))
    simpa only [A,neg_apply,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using h
  have hFloor (x : FiniteCoreRows S) : δ*‖x‖ ≤ ‖A x‖ := by
    simpa only [neg_apply,norm_neg] using
      norm_lower_of_positiveLiftSubspace (-A) P δ hδ hDim hPos x
  obtain ⟨M,hM,_⟩ := exists_finiteSectionEquiv_of_norm_floor A δ hδ hFloor
  let N := negCenteredEquiv M
  have hMA (x : FiniteCoreRows S) : M x = A x :=
    congrArg (fun F : FiniteCoreRows S →L[ℂ] FiniteCoreRows S => F x) hM
  have hN (u : P) : δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
      2*(inner ℂ u.val.2 (N u.val.1)).re -
        (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+‖(literalFiniteLeft S).adjoint u.val.2‖^2) := by
    change _ ≤ 2*(inner ℂ u.val.2 (-M u.val.1)).re - _
    simpa only [hMA,A,inner_neg_right,Complex.neg_re,mul_neg,neg_mul] using hPositive u
  have hR : ‖literalFiniteRight S‖ ≤ b :=
    (norm_literalFiniteRight_le S).trans (le_add_of_nonneg_left zero_le_one)
  have hBound := norm_centeredReturnGain_le_strictGainFactor N
    (literalFiniteLeft S) (literalFiniteRight S) P δ b hδ hb hR hDim hN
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

/-- The seven physical panels reduce to a uniform positive subspace of
half dimension in each enlarged finite literal lift. -/
theorem noFlatOn_middle_of_uniform_positiveLiteralLift
    (hTrial : ∀ i e, e ∈ Set.Icc ((windowRow i).lower : ℝ) ((windowRow i).upper : ℝ) →
      ∃ (seed : Finset TransverseIndex) (δ : ℝ), 0 < δ ∧ ∀ S : Finset TransverseIndex, seed ⊆ S →
        ∃ P : Submodule ℂ (FiniteCoreRows S × FiniteCoreRows S),
          Module.finrank ℂ P = Module.finrank ℂ (FiniteCoreRows S) ∧
          ∀ u : P, δ*(‖u.val.1‖^2+‖u.val.2‖^2) ≤
            -2*(inner ℂ u.val.2 (finiteCenteredCore S i e u.val.1)).re -
              (1/2 : ℝ)*(‖literalFiniteRight S u.val.1‖^2+
                ‖(literalFiniteLeft S).adjoint u.val.2‖^2)) :
    NoFlatOn Class49.tensor.field
      (Set.Icc (Class56.physicalScale*(718/100)) (Class56.physicalScale*(1238/100))) := by
  apply noFlatOn_middle_of_uniform_literal_finiteSections
  intro i e he
  obtain ⟨seed,δ,hδ,hs⟩ := hTrial i e he
  have hFactor := strictGainFactor_pos_lt_two
    (b := 1+‖literalRightOperator‖) hδ (by positivity)
  refine ⟨seed,δ,strictGainFactor δ (1+‖literalRightOperator‖),hδ,hFactor.1.le,hFactor.2,?_⟩
  intro S hS
  obtain ⟨P,hDim,hPositive⟩ := hs S hS
  exact exists_literalSection_equiv_of_positiveLift S i e P δ hδ hDim hPositive

end PeriodicAcoustic.Class63
