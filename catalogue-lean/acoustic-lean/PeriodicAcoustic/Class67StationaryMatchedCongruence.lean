import PeriodicAcoustic.Class67StationaryMatchedGap
import PeriodicAcoustic.Class66MatchedWeakGauge

/-! The original matched stationary tensor is congruent to the
normalized signed graph pencil, with a common scalar correction. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class67

open Class43 Class47 Class66

attribute [local instance] circleHaarMeasureSpace

/-- The literal tensor with fixed matching and constant slope after the
periodic shear. -/
def stationaryMatchedField (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (γ : ℝ) : Field :=
  fun x i j => (if i = 0 ∧ j = 0 then α x else 0) +
    (1 + γ * α x) * stationaryField 0 G c x i j

theorem stationaryMatchedField_scale (α f : Cell → ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hα : ∀ x, 0 < α x) (hf : ∀ x, f x ^ 2 = 1 + γ * α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (x : Cell) (i j : Fin 3) :
    stationaryMatchedField α G c γ x i j =
      stationaryField (fun w => matchedAxialCoefficient (α w) γ) G c x i j * f x ^ 2 := by
  rw [hf]
  unfold stationaryMatchedField stationaryField matchedAxialCoefficient
  by_cases hij : i = 0 ∧ j = 0
  · simp [hij, add_mul]
    rw [div_mul_cancel₀ _ (matchedScale_pos (hα x) hγ).ne', mul_comm]
    ring
  · simp only [hij, ite_false, zero_add]
    rw [mul_comm]

theorem stationaryMatchedField_continuous (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (γ : ℝ) (i j : Fin 3) :
    Continuous (fun x => stationaryMatchedField α G c γ x i j) := by
  apply Continuous.add
  · split_ifs
    · exact hα
    · exact continuous_const
  · exact (continuous_const.add (continuous_const.mul hα)).mul
      (stationaryField_continuous 0 G c continuous_const hG i j)

private theorem phaseCorrection_algebra {F : Type*} [AddCommGroup F] [Module ℂ F]
    (P D Q W : F) (r t k q : ℂ) (hQ : (r+t)^2+k = r^2+t*(2*r)-q) :
    P + (r+t) • D + (r+t)^2 • Q + k • Q + W =
      P + r • D + r^2 • Q + t • (D + (2*r) • Q) - q • Q + W := by
  calc
    _ = P + (r+t) • D + ((r+t)^2+k) • Q + W := by
      rw [add_smul ((r+t)^2) k Q]
      abel
    _ = _ := by
      rw [hQ, add_smul r t D, sub_smul (r^2+t*(2*r)) q Q, add_smul (r^2) (t*(2*r)) Q]
      simp only [smul_add, smul_smul]
      abel

set_option maxHeartbeats 650000 in
theorem matchedStationaryGraphPencil_physicalPhase
    (b : Cell → ℝ) (hb : Continuous b) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (β c : Fin 2 → ℝ)
    (hB : BoundedField (stationaryField b G c)) (E τ₀ τ : ℝ) (W : CellL2 →L[ℂ] CellL2) :
    matchedStationaryGraphPencil b hb G β c hB E (1/2) (τ₀ / (2 * Real.pi))
      (τ / (2 * Real.pi)) W =
    formPencil (stationaryField b G c) hB E (linkedPhase β c Real.pi) +
      (Complex.I * (τ : ℂ)) • (axialProfileDerivative b hb +
        ((2 * Real.pi : ℝ) : ℂ) • axialProfileQuadratic b hb) -
      ((τ₀^2 : ℝ) : ℂ) • axialProfileQuadratic b hb + fixedGraphPotential W := by
  let R := 2 * Real.pi
  have hR : R ≠ 0 := by dsimp [R]; positivity
  have hz : (R : ℂ) * (((1/2 : ℝ) : ℂ) + Complex.I * ((τ / R : ℝ) : ℂ)) =
      (Real.pi : ℂ) + Complex.I * (τ : ℂ) := by
    push_cast
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    field_simp [hRc]
    dsimp only [R]
    push_cast
    ring
  have hScale : Class56.physicalScale * ((τ / R)^2 - (τ₀ / R)^2) = τ^2 - τ₀^2 := by
    have hScaleR : Class56.physicalScale = R^2 := by
      dsimp [Class56.physicalScale, R]
      ring
    rw [hScaleR]
    field_simp [hR]
  unfold matchedStationaryGraphPencil
  change complexFormPencil (stationaryField b G c) hB E (complexLinkedPhase β c
    ((R : ℂ) * (((1/2 : ℝ) : ℂ) + Complex.I * ((τ / R : ℝ) : ℂ)))) +
    ((Class56.physicalScale * ((τ / R)^2 - (τ₀ / R)^2) : ℝ) : ℂ) • axialProfileQuadratic b hb +
      fixedGraphPotential W = _
  rw [hz, hScale, complexStationaryPencil_linkedQuadratic b G β c hb hG,
    stationaryFormPencil_linked_quadratic b G β c hb hG hB E Real.pi]
  have hSmul (r : ℝ) (T : formGraph 0 →L[ℂ] formGraph 0) : r • T = (r : ℂ) • T := by
    ext u : 1
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (T u)
  simp only [hSmul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  let P := formPencil (stationaryField b G c) hB E (linkedPhase β c 0)
  let D := axialProfileDerivative b hb
  let Q := axialProfileQuadratic b hb
  let r : ℂ := (Real.pi : ℂ)
  let t : ℂ := Complex.I * (τ : ℂ)
  let q : ℂ := (τ₀ : ℂ)^2
  let k : ℂ := (τ : ℂ)^2 - q
  change P + (r+t) • D + (r+t)^2 • Q + k • Q + fixedGraphPotential W =
    P + r • D + r^2 • Q + t • (D + (2*r) • Q) - q • Q + fixedGraphPotential W
  have hQ : (r+t)^2+k = r^2+t*(2*r)-q := by
    dsimp only [t,k]
    rw [add_pow_two,mul_pow,Complex.I_sq]
    ring
  exact phaseCorrection_algebra P D Q (fixedGraphPotential W) r t k q hQ

private theorem potential_eq_of_ae_symbol
    (W₁ W₂ : CellL2 →L[ℂ] CellL2) (w : Cell → ℂ)
    (h₁ : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W₁ v x = w x * v x)
    (h₂ : ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W₂ v x = w x * v x) : W₁ = W₂ := by
  ext v : 1
  apply Lp.ext
  filter_upwards [h₁ v, h₂ v] with x h₁x h₂x using h₁x.trans h₂x.symm

set_option maxHeartbeats 1200000 in
theorem exists_common_matchedStationary_congruence
    (α f : Cell → ℝ) (γ : ℝ) (hγ : 0 ≤ γ) (hα : ∀ x, 0 < α x)
    (hDensity : ∀ x, f x^2 = 1 + γ * α x) (hfPos : ∀ x, 1 ≤ f x)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hb : Continuous fun x => matchedAxialCoefficient (α x) γ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j)) (hGs : ∀ y i j, G y i j = G y j i)
    (c : Fin 2 → ℝ) (hA : BoundedField (stationaryMatchedField α G c γ))
    (hB : BoundedField (stationaryField (fun x => matchedAxialCoefficient (α x) γ) G c))
    (p : Fin 3 → Cell → ℂ) (hp : ∀ i, SmoothPeriodicScalar (p i))
    (hFlux : ∀ i, scalarPhysicalFlux (stationaryField (fun x => matchedAxialCoefficient (α x) γ)
      G c) f i =ᵐ[volume] p i) (τ₀ : ℝ) :
    ∃ W : CellL2 →L[ℂ] CellL2, ∀ (E : ℝ) (_ : 0 ≤ E) (β : Fin 2 → ℝ),
      ∃ J : formGraph 0 →L[ℂ] formGraph 0, Function.Bijective J ∧
        J.adjoint.comp ((matchedStationaryGraphPencil (fun x => matchedAxialCoefficient (α x) γ)
          hb G β c hB E (1/2) (τ₀ / (2 * Real.pi)) (matchedHeight τ₀ γ E / (2 * Real.pi)) W).comp J) =
        complexFormPencil (stationaryMatchedField α G c γ) hA E
          (complexLinkedPhase β c ((Real.pi : ℂ) + Complex.I * (matchedHeight τ₀ γ E : ℝ))) := by
  let A := stationaryMatchedField α G c γ
  let b := fun x => matchedAxialCoefficient (α x) γ
  have hScale := stationaryMatchedField_scale α f γ hγ hα hDensity G c
  obtain ⟨W, _, _, _, hW⟩ :=
    exists_original_matchedPencil_congruence A hA α f γ hγ hα hDensity hfPos hf hb
      G hGc hGs 0 c hB hScale p hp hFlux Real.pi τ₀ 0 le_rfl
  refine ⟨W, fun E hE β => ?_⟩
  obtain ⟨W', J, hJ, hC, hW'⟩ :=
    exists_original_matchedPencil_congruence A hA α f γ hγ hα hDensity hfPos hf hb
      G hGc hGs β c hB hScale p hp hFlux Real.pi τ₀ E hE
  have hWW : W' = W := potential_eq_of_ae_symbol W' W _ hW' hW
  refine ⟨J,hJ,?_⟩
  rw [matchedStationaryGraphPencil_physicalPhase b hb G hGc, ← hWW]
  exact hC

end PeriodicAcoustic.Class67
