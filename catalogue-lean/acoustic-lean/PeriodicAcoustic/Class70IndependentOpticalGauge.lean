import PeriodicAcoustic.Class70IndependentOpticalField
import PeriodicAcoustic.AdjugateConductivity
import PeriodicAcoustic.VariableScalarConductivity

/-! Undo the actual inverse-Jacobian density by a half-density
congruence. The arbitrary prescribed axial benchmark appears in
the resulting scalar term and in the gauge, while the normalized
principal tensor is exactly the fast layered reference. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter Set
open scoped ContDiff Matrix BigOperators

namespace PeriodicAcoustic.Class70

attribute [local instance] circleHaarMeasureSpace

theorem independentOpticalReference_smooth
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hb : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => b j t)) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (independentOpticalReference b u N x i j : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  change ContDiff ℝ ∞ ((fun x => independentOpticalReference b u N x i j) ∘ torusProjection)
  unfold independentOpticalReference
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact contDiff_const
    · have he (x : Phase) : N • torusProjection x 0 = (((N : ℝ)*x 0 : ℝ) : UnitAddCircle) := by
        change N • (x 0 : UnitAddCircle) = _
        rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
      have hcomp : ContDiff ℝ ∞ (fun x : Phase => b j (((N : ℝ)*x 0 : ℝ) : UnitAddCircle)) :=
        (hb j).comp (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 3)))
      change ContDiff ℝ ∞ (fun x : Phase => b j (N • torusProjection x 0) / independentOpticalLength u j ^ 2)
      simp_rw [he]
      exact hcomp.div_const _
  · simp only [Matrix.diagonal_apply_ne _ h]
    exact contDiff_const

def independentOpticalHalfDensity
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ) (x : Cell) : ℝ :=
  Real.sqrt (α (displacementMap D.inverse x)*displacementJacobian D.inverse x)

theorem independentOpticalHalfDensity_pos
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ) (hPos : ∀ x, 0 < α x) (x : Cell) :
    0 < independentOpticalHalfDensity D α x :=
  Real.sqrt_pos.mpr (mul_pos (hPos _) (displacementJacobian_pos_of_inverse D.smooth_inverse
    D.smooth_forward D.right x))

theorem independentOpticalHalfDensity_smooth
    {J : Fin 2 → ℝ → ℝ} {C : ∀ j, AxialOpticalChart (J j)}
    (D : AngularOpticalDisplacement C) (α : Cell → ℝ) (hPos : ∀ x, 0 < α x)
    (hα : ContDiff ℝ ∞ (α ∘ torusProjection)) :
    SmoothPeriodicScalar (fun x => (independentOpticalHalfDensity D α x : ℂ)) := by
  have hJ := D.smooth_inverse.jacobian_smooth_of_inverse D.smooth_forward D.right
  have he : independentOpticalHalfDensity D α ∘ torusProjection = fun x =>
      Real.sqrt (((α ∘ torusProjection) ∘ displacementLift D.inverse) x *
        (displacementJacobian D.inverse ∘ torusProjection) x) := by
    funext x
    simp only [Function.comp_apply,displacementLift_descends,independentOpticalHalfDensity]
  apply Complex.ofRealCLM.contDiff.comp
  change ContDiff ℝ ∞ (independentOpticalHalfDensity D α ∘ torusProjection)
  rw [he]
  apply ((hα.comp D.smooth_inverse.lift).mul hJ).sqrt
  intro x
  exact (mul_pos (hPos _) (displacementJacobian_pos_of_inverse D.smooth_inverse
    D.smooth_forward D.right _)).ne'

theorem independentProfile_present_iff_opticalReference
    (α : Cell → ℝ) (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ)
    (hα : ContDiff ℝ ∞ (α ∘ torusProjection)) (hαPos : ∀ x, 0 < α x)
    (hb : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => b j t)) (huPos : ∀ j z, 0 < u j z)
    {C : ∀ j, AxialOpticalChart (independentOpticalJacobian u j)}
    (D : AngularOpticalDisplacement C) (E : ℝ) :
    let B := independentOpticalReference b u N
    let f := independentOpticalHalfDensity D α
    ∃ W : CellL2 →L[ℂ] CellL2,
      (∀ k, Present (independentProfileField α b u N) k E ↔ PresentWithPotential B W k 0) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
        ((-(E : ℂ))/(α (displacementMap D.inverse x) : ℂ) -
          (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*v x := by
  intro B f
  let A := D.pushedField (independentProfileField α b u N)
  let ρ := displacementJacobian D.inverse
  let p := scalarPhysicalFlux B f
  obtain ⟨hρ,hOpt⟩ := D.pushedField_present_iff_weighted (independentProfileField α b u N)
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hfPos (x : Cell) : 0 < f x := independentOpticalHalfDensity_pos D α hαPos x
  have hfSq (x : Cell) : f x^2 = α (displacementMap D.inverse x)*ρ x := by
    exact Real.sq_sqrt (mul_pos (hαPos _) (displacementJacobian_pos_of_inverse
      D.smooth_inverse D.smooth_forward D.right x)).le
  have hf := independentOpticalHalfDensity_smooth D α hαPos hα
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hlo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hB := independentOpticalReference_smooth b u N hb
  have hBc (i j : Fin 3) : Continuous (fun x => B x i j) :=
    Complex.continuous_re.comp (hB i j).continuous
  have hBSym (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [B,independentOpticalReference,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hEq (x : Cell) (i j : Fin 3) : A x i j = B x i j*f x^2 := by
    change D.pushedField (independentProfileField α b u N) x i j = B x i j*f x^2
    rw [independentProfile_pushed_angularPrincipal α b u N huPos D x,hfSq x]
    change (α (displacementMap D.inverse x)*ρ x)*B x i j = B x i j*(α (displacementMap D.inverse x)*ρ x)
    exact mul_comm _ _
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
