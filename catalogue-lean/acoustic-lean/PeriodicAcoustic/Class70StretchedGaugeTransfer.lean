import PeriodicAcoustic.Class70LayeredDisplacement
import PeriodicAcoustic.VariableScalarConductivity

/-! Scalar normalization after the stretched shear, with the exact
zero-order term in the original weak eigenvalue problem. -/

noncomputable section

open UnitAddTorus MeasureTheory Filter Set
open scoped ContDiff BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class70

attribute [local instance] circleHaarMeasureSpace

def stretchedLayeredScalar (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ)
    (d ν : ℝ) (x : Cell) : ℝ :=
  α (displacementMap (stretchedLayeredDisplacement ψ (-d)) x)+ν

def stretchedLayeredNormalizedField (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ)
    (d ν : ℝ) (A : Field) : Field :=
  fun x i j => (stretchedLayeredScalar α ψ d ν x)⁻¹*stretchedLayeredPushedField ψ d A x i j

theorem stretchedLayeredNormalizedField_eq_reference_add
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (ψ : Fin 2 → UnitAddCircle → ℝ) (c : Fin 2 → ℝ) (d ν : ℝ) (R : Field)
    (ha : ∀ t, a t ≠ 0) (hα : ∀ x, α x+ν ≠ 0)
    (hSlope : ∀ (j : Fin 2) (y : Cell),
      realCoordinateDeriv 0 (fun z : Cell => ψ j (z 0)) y = c j-v (y 0) j/a (y 0))
    (x : Cell) :
    let y := displacementMap (stretchedLayeredDisplacement ψ (-d)) x
    let J := layeredShearMatrix (fun j => c j-v (y 0) j/a (y 0))
    let B := layeredBlock 1 c (fun i j => transverseSchurShape (a (x 0)) (v (x 0)) (G (x 0)) i j+c i*c j)
    let U := (α y+ν)⁻¹ • (J*(Matrix.of (R y)-ν • Matrix.single 0 0 1)*J.transpose)
    Matrix.of (stretchedLayeredNormalizedField α ψ d ν
      (stretchedLayeredMatchedField α a v G d ν R) x) =
      transverseStretch d*(B+U)*transverseStretch d := by
  intro y J B U
  let A := stretchedLayeredMatchedField α a v G d ν R
  let Jd := layeredShearMatrix (fun j => d*(c j-v (y 0) j/a (y 0)))
  have hJ : Matrix.of (displacementMatrix (stretchedLayeredDisplacement ψ d) y) = Jd := by
    simp only [Jd,displacementMatrix_stretchedLayeredDisplacement,hSlope]
  have hField : Matrix.of (stretchedLayeredNormalizedField α ψ d ν A x) =
      (α y+ν)⁻¹ • (Jd*Matrix.of (A y)*Jd.transpose) := by
    ext i j
    simp only [stretchedLayeredNormalizedField,stretchedLayeredScalar,Matrix.of_apply,Matrix.smul_apply,
      smul_eq_mul,stretchedLayeredPushedField,← hJ,y]
  have ht : y 0 = x 0 := stretchedLayeredDisplacement_map_axial ψ (-d) x
  rw [hField]
  have h := stretchedLayeredMatchedField_normalized_principal α a v G c d ν R y (ha (y 0)) (hα y)
  exact h.trans (by rw [show
    layeredBlock 1 c (fun i j => transverseSchurShape (a (y 0)) (v (y 0)) (G (y 0)) i j+c i*c j) = B by
      dsimp only [B]
      rw [ht]])

theorem stretchedLayeredScalar_contDiff
    (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ) (d ν : ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hψ : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle))) :
    ContDiff ℝ ∞ (stretchedLayeredScalar α ψ d ν ∘ torusProjection) := by
  have hαR : ContDiff ℝ ∞ (α ∘ torusProjection) := Complex.reCLM.contDiff.comp hα
  let ξ := stretchedLayeredDisplacement ψ (-d)
  have hξ := smooth_stretchedLayeredDisplacement ψ (-d) hψ
  have he : stretchedLayeredScalar α ψ d ν ∘ torusProjection =
      (α ∘ torusProjection) ∘ displacementLift ξ + fun _ => ν := by
    funext z
    simp only [Function.comp_apply,Pi.add_apply,stretchedLayeredScalar,ξ,displacementLift_descends]
  rw [he]
  exact (hαR.comp hξ.lift).add contDiff_const

/-- The original physical fibre is present precisely when the
normalized stretched tensor with its fixed-energy scalar term is present. -/
theorem exists_stretchedLayered_present_iff_normalized_potential
    (α : Cell → ℝ) (ψ : Fin 2 → UnitAddCircle → ℝ) (d ν : ℝ) (A : Field)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hPos : ∀ x, 0 < α x) (hν : 0 ≤ ν)
    (hψ : ∀ j, ContDiff ℝ ∞ (fun t : ℝ => ψ j (t : UnitAddCircle)))
    (hSym : ∀ x i j, stretchedLayeredNormalizedField α ψ d ν A x i j =
      stretchedLayeredNormalizedField α ψ d ν A x j i)
    (hB : ∀ i j, SmoothPeriodicScalar (fun x => (stretchedLayeredNormalizedField α ψ d ν A x i j : ℂ)))
    (E : ℝ) :
    let B := stretchedLayeredNormalizedField α ψ d ν A
    let f := fun x => Real.sqrt (stretchedLayeredScalar α ψ d ν x)
    ∃ W : CellL2 →L[ℂ] CellL2, (∀ k, Present A k E ↔ PresentWithPotential B W k 0) ∧
      ∀ v, ∀ᵐ x ∂(volume : Measure Cell), W v x =
        ((-(E : ℂ))/(f x : ℂ)^2 - (∑ i, scalarMomentum i (scalarPhysicalFlux B f i) x)/(f x : ℂ))*v x := by
  intro B f
  let ρ := stretchedLayeredScalar α ψ d ν
  let C := stretchedLayeredPushedField ψ d A
  have hPosρ (x : Cell) : 0 < ρ x := add_pos_of_pos_of_nonneg (hPos _) hν
  have hf : SmoothPeriodicScalar (fun x => (f x : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp
      ((stretchedLayeredScalar_contDiff α ψ d ν hα hψ).sqrt (fun z => (hPosρ (torusProjection z)).ne'))
  have hfC : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfC.continuousOn
  have hfPos : 0 < f z := Real.sqrt_pos.2 (hPosρ z)
  have hFloor : ∀ᵐ x ∂(volume : Measure Cell), f z ≤ f x :=
    Eventually.of_forall fun x => hz (mem_univ x)
  have hEq (x : Cell) (i j : Fin 3) : C x i j = B x i j*f x^2 := by
    change C x i j = (ρ x)⁻¹*C x i j*(Real.sqrt (ρ x))^2
    rw [Real.sq_sqrt (hPosρ x).le, mul_right_comm, inv_mul_cancel₀ (hPosρ x).ne', one_mul]
  have hBcont (i j : Fin 3) : Continuous (fun x => B x i j) :=
    Complex.continuous_re.comp (hB i j).continuous
  have hCcont (i j : Fin 3) : Continuous (fun x => C x i j) := by
    have he : (fun x => C x i j) = fun x => B x i j*f x^2 := funext fun x => hEq x i j
    rw [he]
    exact (hBcont i j).mul (hfC.pow 2)
  let p := scalarPhysicalFlux B f
  obtain ⟨W,hGauge,hSymbol⟩ := variableScalar_congruence_with_symbol C B
    (continuous_boundedField hCcont) (continuous_boundedField hBcont) hSym f hf hfPos hFloor
    hEq p (smooth_scalarPhysicalFlux B f hB hf) (fun _ => EventuallyEq.rfl) 0 E
  have hZero (k : Phase) : Present C k E ↔ PresentWithPotential C 0 k E := by
    simp only [Present,PresentWithPotential,zero_apply,inner_zero_right,add_zero]
  have hSymbol₀ (v : CellL2) : ∀ᵐ x ∂(volume : Measure Cell),
      (0 : CellL2 →L[ℂ] CellL2) v x = (0 : ℂ)*v x := by
    simp only [zero_apply,zero_mul]
    exact Lp.coeFn_zero ℂ 2 volume
  refine ⟨W,fun k => ((stretchedLayeredPushedField_present_iff ψ d hψ A k E).symm.trans
    ((hZero k).trans (hGauge k))),fun v => ?_⟩
  simpa only [zero_sub,p] using hSymbol (fun _ => 0) hSymbol₀ v

end PeriodicAcoustic.Class70
