import PeriodicAcoustic.Class70IndependentOpticalPerturbation

/-! The weak-fiber half-density correspondence allows an arbitrary
smooth symmetric additive principal perturbation. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter Set
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class70

attribute [local instance] circleHaarMeasureSpace

def perturbedOpticalReference {J : Fin 2 → ℝ → ℝ}
    {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ)
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) (R : Field) : Field :=
  fun x i j => independentOpticalReference b u N x i j+normalizedAngularPrincipalError D α R x i j

private theorem normalizedAngularPrincipalError_transpose {J : Fin 2 → ℝ → ℝ}
    {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ) (R : Field)
    (hSym : ∀ x i j, R x i j = R x j i) (x : Cell) :
    (normalizedAngularPrincipalError D α R x)ᵀ = normalizedAngularPrincipalError D α R x := by
  let y := displacementMap D.inverse x
  let P := Matrix.of (displacementMatrix D.forward y)
  have hR : (Matrix.of (R y))ᵀ = Matrix.of (R y) := by
    ext i j
    exact hSym y j i
  change ((α y)⁻¹ • (P*Matrix.of (R y)*Pᵀ))ᵀ = _
  rw [Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hR,
    ← Matrix.mul_assoc]
  rfl

theorem independentProfile_perturbation_present_iff_opticalReference
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : ContDiff ℝ ∞ (α ∘ torusProjection)) (hαPos : ∀ x, 0 < α x)
    (hb : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => b j t)) (huPos : ∀ j z, 0 < u j z)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (R : Field) (E : ℝ)
    (hR : ∀ x i j, R x i j = R x j i)
    (hRsm : ∀ i j, SmoothPeriodicScalar (fun x => (normalizedAngularPrincipalError D α R x i j : ℂ))) :
    let B := perturbedOpticalReference D α b u N R
    let f := independentOpticalHalfDensity D α
    ∃ W : CellL2 →L[ℂ] CellL2,
      (∀ k, Present (independentProfileField α b u N+R) k E ↔ PresentWithPotential B W k 0) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
        ((-(E : ℂ))/(α (displacementMap D.inverse x) : ℂ) -
          (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*v x := by
  intro B f
  let A := D.pushedField (independentProfileField α b u N+R)
  let ρ := displacementJacobian D.inverse
  let p := scalarPhysicalFlux B f
  obtain ⟨hρ,hOpt⟩ := D.pushedField_present_iff_weighted (independentProfileField α b u N+R)
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hfPos (x : Cell) : 0 < f x := independentOpticalHalfDensity_pos D α hαPos x
  have hfSq (x : Cell) : f x^2 = α (displacementMap D.inverse x)*ρ x :=
    Real.sq_sqrt (mul_pos (hαPos _) (displacementJacobian_pos_of_inverse D.smooth_inverse
      D.smooth_forward D.right x)).le
  have hf := independentOpticalHalfDensity_smooth D α hαPos hα
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hlo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hB (i j : Fin 3) : SmoothPeriodicScalar (fun x => (B x i j : ℂ)) := by
    change ContDiff ℝ ∞ ((fun x => ((perturbedOpticalReference D α b u N R x i j : ℝ) : ℂ)) ∘ torusProjection)
    simp only [perturbedOpticalReference,Complex.ofReal_add]
    exact (independentOpticalReference_smooth b u N hb i j).add (hRsm i j)
  have hBc (i j : Fin 3) : Continuous (fun x => B x i j) :=
    Complex.continuous_re.comp (hB i j).continuous
  have hBSym (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    have h := congrFun (congrFun (normalizedAngularPrincipalError_transpose D α R hR x) j) i
    change normalizedAngularPrincipalError D α R x i j = normalizedAngularPrincipalError D α R x j i at h
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [B,perturbedOpticalReference,independentOpticalReference,Matrix.diagonal_apply_ne _ hij,
        Matrix.diagonal_apply_ne _ (Ne.symm hij),zero_add,h]
  have hEq (x : Cell) (i j : Fin 3) : A x i j = B x i j*f x^2 := by
    have h := congrFun (congrFun (independentProfile_pushed_perturbation α b u N hαPos huPos D R x) i) j
    exact h.trans (mul_comm _ _)
  have hAc (i j : Fin 3) : Continuous (fun x => A x i j) := by
    simp_rw [hEq]
    exact (hBc i j).mul (hfc.pow 2)
  obtain ⟨W,hGauge,hSymbol⟩ := variableScalar_congruence_with_symbol A B
    (continuous_boundedField hAc) (continuous_boundedField hBc) hBSym f hf (hfPos x₀) hlo
    hEq p (smooth_scalarPhysicalFlux B f hB hf) (fun _ => EventuallyEq.rfl) Q 0
  have hQ (v : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q v x = (-(E : ℂ)*(ρ x : ℂ))*v x := by
    filter_upwards [potentialOperator_ae ρ hρ v,Lp.coeFn_smul (-(E : ℂ)) (potentialOperator ρ hρ v)] with x hx hsmul
    change Q v x = -(E : ℂ)*potentialOperator ρ hρ v x at hsmul
    rw [hsmul,hx,mul_assoc]
  refine ⟨W,fun k => (hOpt E k).trans (hGauge k),fun v => ?_⟩
  filter_upwards [hSymbol (fun x => -(E : ℂ)*(ρ x : ℂ)) hQ v] with x hx
  have hs : (f x : ℂ)^2 = (α (displacementMap D.inverse x) : ℂ)*(ρ x : ℂ) := by
    exact_mod_cast hfSq x
  have hρne : (ρ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (displacementJacobian_pos_of_inverse D.smooth_inverse D.smooth_forward D.right x).ne'
  have hCancel : (-(E : ℂ)*(ρ x : ℂ))/((α (displacementMap D.inverse x) : ℂ)*(ρ x : ℂ)) =
      -(E : ℂ)/(α (displacementMap D.inverse x) : ℂ) :=
    mul_div_mul_right _ _ hρne
  simpa only [Complex.ofReal_zero,sub_zero,hs,hCancel,p] using hx

end PeriodicAcoustic.Class70

