import PeriodicAcoustic.Class66LiteralGaugeInput
import PeriodicAcoustic.Class66MatchedPhysicalSigned

/-! Exact conversion of the original matched physical pencil to the
height and energy used by the normalized shell analysis. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators

namespace PeriodicAcoustic.Class66

open Class43 Class47

attribute [local instance] circleHaarMeasureSpace

theorem physicalScale_eq_period_sq : Class56.physicalScale = (2*Real.pi)^2 := by
  unfold Class56.physicalScale
  ring

theorem matchedHeight_physicalScale (θ₀ γ e : ℝ) (hγ : 0 ≤ γ) (he : 0 ≤ e) :
    matchedHeight (2*Real.pi*θ₀) γ (Class56.physicalScale*e) =
      2*Real.pi*matchedHeight θ₀ γ e := by
  have hq : 0 ≤ Class56.physicalScale := by rw [physicalScale_eq_period_sq]; positivity
  refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp ?_
  change matchedHeight (2*Real.pi*θ₀) γ (Class56.physicalScale*e)^2 =
    (2*Real.pi*matchedHeight θ₀ γ e)^2
  rw [matchedHeight_sq _ _ _ hγ (mul_nonneg hq he),
    mul_pow (2*Real.pi) (matchedHeight θ₀ γ e) 2,matchedHeight_sq _ _ _ hγ he,
    physicalScale_eq_period_sq]
  ring

private theorem frozenAxialQuadratic_algebra {X : Type*} [AddCommGroup X] [Module ℂ X]
    (P D Q : X) (r τ₀ τ : ℝ) :
    P + ((r : ℂ)+Complex.I*(τ : ℂ)) • D + ((r : ℂ)+Complex.I*(τ : ℂ))^2 • Q +
      ((τ : ℂ)^2-(τ₀ : ℂ)^2) • Q =
    P + (r : ℂ) • D + (r : ℂ)^2 • Q +
      (Complex.I*(τ : ℂ)) • (D+(2*(r : ℂ)) • Q) - (τ₀ : ℂ)^2 • Q := by
  let x := (r : ℂ)
  let t := Complex.I*(τ : ℂ)
  let y := (τ₀ : ℂ)^2
  let k := (τ : ℂ)^2-y
  change P+(x+t) • D+(x+t)^2 • Q+k • Q = P+x • D+x^2 • Q+t • (D+(2*x) • Q)-y • Q
  have hQ : (x+t)^2+k = x^2+t*(2*x)-y := by
    dsimp only [t,k]
    rw [add_pow_two,mul_pow,Complex.I_sq]
    ring
  rw [add_assoc _ ((x+t)^2 • Q) (k • Q),← add_smul _ _ Q,hQ,
    add_smul x t D,sub_smul (x^2+t*(2*x)) y Q,add_smul (x^2) (t*(2*x)) Q]
  simp only [smul_add,smul_smul]
  abel

private theorem complex_add_frozenAxialQuadratic
    (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (β c : Fin 2 → ℝ)
    (hB : BoundedField (stationaryField b G c)) (E r τ₀ τ : ℝ) :
    complexFormPencil (stationaryField b G c) hB E
      (complexLinkedPhase β c ((r : ℂ)+Complex.I*(τ : ℂ))) +
      ((τ^2-τ₀^2 : ℝ) : ℂ) • axialProfileQuadratic b hb =
    formPencil (stationaryField b G c) hB E (linkedPhase β c r) +
      (Complex.I*(τ : ℂ)) • (axialProfileDerivative b hb +
        ((2*r : ℝ) : ℂ) • axialProfileQuadratic b hb) -
      ((τ₀^2 : ℝ) : ℂ) • axialProfileQuadratic b hb := by
  rw [complexStationaryPencil_linkedQuadratic b G β c hb hG,
    stationaryFormPencil_linked_quadratic b G β c hb hG hB E r]
  have hSmul (r : ℝ) (T : formGraph 0 →L[ℂ] formGraph 0) : r • T = (r : ℂ) • T := by
    ext u : 1
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (T u)
  simp only [hSmul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  exact frozenAxialQuadratic_algebra _ _ _ r τ₀ τ

/-- The bounded graph correction exactly restores the fixed real axial
quadratic term at a complex height expressed in Fourier units. -/
theorem matchedStationaryGraphPencil_eq_physical
    (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (β c : Fin 2 → ℝ)
    (hB : BoundedField (stationaryField b G c)) (E a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) :
    let r := 2*Real.pi*a
    let τ₀ := 2*Real.pi*θ₀
    let τ := 2*Real.pi*θ
    matchedStationaryGraphPencil b hb G β c hB E a θ₀ θ W =
      formPencil (stationaryField b G c) hB E (linkedPhase β c r) +
        (Complex.I*(τ : ℂ)) • (axialProfileDerivative b hb +
          ((2*r : ℝ) : ℂ) • axialProfileQuadratic b hb) -
        ((τ₀^2 : ℝ) : ℂ) • axialProfileQuadratic b hb + fixedGraphPotential W := by
  intro r τ₀ τ
  have hz : ((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+Complex.I*(θ : ℂ)) =
      (r : ℂ)+Complex.I*(τ : ℂ) := by
    dsimp only [r,τ]
    push_cast
    ring
  have hScale : Class56.physicalScale*(θ^2-θ₀^2) = τ^2-τ₀^2 := by
    rw [physicalScale_eq_period_sq]
    dsimp only [τ,τ₀]
    ring
  unfold matchedStationaryGraphPencil
  rw [hz,hScale,complex_add_frozenAxialQuadratic b hb G hG β c hB E r τ₀ τ]

set_option maxHeartbeats 2500000 in
/-- Exact congruence with the literal physical tensor at the normalized
matching height, with the original divergence potential. -/
theorem exists_literal_normalized_matchedPencil_congruence
    (α : Cell → ℝ) (C : Fin 2 → Fin 2 → ℝ) (γ : ℝ)
    (hα : ∀ x, 0 < α x) (hγ : 0 ≤ γ) (hC : ∀ i j, C i j = C j i)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (β : Fin 2 → ℝ)
    (a θ₀ e : ℝ) (he : 0 ≤ e) :
    let θ := matchedHeight θ₀ γ e
    let f := matchedHalfDensity α γ
    let b := fun x => matchedAxialCoefficient (α x) γ
    let B := stationaryField b (fun _ => C) 0
    let hb : Continuous b := Complex.reCLM.continuous.comp
      (matchedAxialCoefficient_smooth α γ hα hγ hs).continuous
    let hB := continuous_boundedField (stationaryField_continuous b (fun _ => C) 0 hb
      (fun _ _ => continuous_const))
    let hA := matchedField_bounded α (Complex.reCLM.continuous.comp hs.continuous) C γ
    let E := Class56.physicalScale*e
    let β' := fun j => 2*Real.pi*β j
    ∃ (W : CellL2 →L[ℂ] CellL2) (J : formGraph 0 →L[ℂ] formGraph 0), Function.Bijective J ∧
      J.adjoint.comp ((matchedStationaryGraphPencil b hb (fun _ => C) β' 0 hB E a θ₀ θ W).comp J) =
        complexFormPencil (matchedField α C γ) hA E
          (complexLinkedPhase β' 0 (((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+Complex.I*(θ : ℂ)))) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
          (-(∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*v x := by
  intro θ f b B hb hB hA E β'
  have hE : 0 ≤ E := mul_nonneg (by rw [physicalScale_eq_period_sq]; positivity) he
  obtain ⟨W,J,hJ,hId,hSymbol⟩ := exists_literal_matchedPencil_congruence α C γ hα hγ hC hs β'
    (2*Real.pi*a) (2*Real.pi*θ₀) E hE
  have hτ : matchedHeight (2*Real.pi*θ₀) γ E = 2*Real.pi*θ :=
    matchedHeight_physicalScale θ₀ γ e hγ he
  rw [hτ] at hId
  rw [← matchedStationaryGraphPencil_eq_physical b hb (fun _ => C) (fun _ _ => continuous_const)
    β' 0 hB E a θ₀ θ W] at hId
  have hPhase : (((2*Real.pi*a : ℝ) : ℂ)+Complex.I*((2*Real.pi*θ : ℝ) : ℂ)) =
      ((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+Complex.I*(θ : ℂ)) := by
    push_cast
    ring
  rw [hPhase] at hId
  exact ⟨W,J,hJ,hId,hSymbol⟩

end PeriodicAcoustic.Class66
