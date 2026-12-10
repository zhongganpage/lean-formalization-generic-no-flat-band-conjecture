import PeriodicAcoustic.Class37LayeredOpticalChart
import PeriodicAcoustic.Class37FixedDensityPotential

/-! The layered optical chart and density normalization on the actual
periodic weak form and its spectral parameter. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace Matrix

namespace PeriodicAcoustic.Class37

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem padded_congruence (a : ℝ) (D G H : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ i j, (∑ p, ∑ r, D i p*G p r*D j r) = H i j) (i j : Fin 3) :
    (∑ p, ∑ r, paddedTransverseMatrix 1 D i p*paddedTransverseMatrix a G p r*
      paddedTransverseMatrix 1 D j r) = paddedTransverseMatrix a H i j := by
  have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
  have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      simp only [h1,h2,paddedTransverseMatrix_zero_succ,zero_mul,add_zero]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.sum_univ_succ]
    · simp [Fin.sum_univ_succ]
      rw [h1,h2]
      simpa only [paddedTransverseMatrix_succ_succ,Fin.sum_univ_two] using h i j

/-- Carry a variable transverse principal block through its periodic
coordinate chart, retaining the inverse Jacobian on the mass. -/
theorem transverseProductDisplacement_present_iff_variable_weighted
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G H : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η (transverseTorusProjection y) i p *
      G (transverseTorusProjection y) p r * transverseDisplacementMatrix η (transverseTorusProjection y) j r) =
      H (transverseTorusProjection (transverseDisplacementLift η y)) i j) (a : ℝ) :
    let ρ := displacementJacobian (transverseProductDisplacement ζ)
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      Present (stationaryField (fun _ => a) G 0) k E ↔
        PresentWithPotential (fun x i j => ρ x*paddedTransverseMatrix a (H (transversePoint x)) i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let χ := transverseProductDisplacement η
  let ψ := transverseProductDisplacement ζ
  have hχ := transverseProductDisplacement_smooth η hη
  have hψ := transverseProductDisplacement_smooth ζ hζ
  have hleft := transverseProductDisplacement_leftInverse η ζ hl
  have hright := transverseProductDisplacement_leftInverse ζ η hr
  let ρ := displacementJacobian ψ
  apply smooth_displacement_present_iff_weighted χ ψ hχ hψ hleft hright (stationaryField (fun _ => a) G 0)
    (fun x i j => ρ x*paddedTransverseMatrix a (H (transversePoint x)) i j)
  intro x i j
  rw [← mul_assoc,inverse_displacement_jacobian hχ hψ hleft,one_mul,transverseProductDisplacement_matrix]
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  let Y : TransversePhase := fun l => y l.succ
  have hy : transversePoint (torusProjection y) = transverseTorusProjection Y := rfl
  have hxy : transversePoint (displacementMap χ (torusProjection y)) =
      transverseTorusProjection (transverseDisplacementLift η Y) := by
    rw [← displacementLift_descends]
    rfl
  rw [hy,hxy]
  exact (padded_congruence a (transverseDisplacementMatrix η (transverseTorusProjection Y))
    (G (transverseTorusProjection Y)) (H (transverseTorusProjection (transverseDisplacementLift η Y)))
    (hG Y) i j).symm

private theorem momentum_depends_last {f : Cell → ℂ}
    (hf : ∀ x y : Cell, x 2 = y 2 → f x = f y) (i : Fin 3) :
    ∀ x y : Cell, x 2 = y 2 → scalarMomentum i f x = scalarMomentum i f y := by
  intro x y h
  have he : (fun t : ℝ => f (x+coordinateShift i t)) =
      fun t => f (y+coordinateShift i t) := by
    funext t
    apply hf
    simp only [Pi.add_apply,h]
  simp only [scalarMomentum,coordinateDeriv,he]

private theorem momentum_zero_of_depends_last {f : Cell → ℂ}
    (hf : ∀ x y : Cell, x 2 = y 2 → f x = f y) {i : Fin 3} (hi : i ≠ 2) :
    scalarMomentum i f = 0 := by
  funext x
  have he : (fun t : ℝ => f (x+coordinateShift i t)) = fun _ => f x := by
    funext t
    apply hf
    simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hi)]
  simp [scalarMomentum,coordinateDeriv,he]

private theorem momentum_twice_real (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) (x : Cell) :
    let Y := scalarMomentum i (scalarMomentum i (fun x => (f x : ℂ))) x
    (Y.re : ℂ) = Y := by
  let D := scalarMomentum i (fun x => (f x : ℂ))
  have hre (z : Cell) : (D z).re = 0 := by
    simp [D,scalarMomentum,coordinateDeriv_ofReal f hf i,Complex.mul_re]
  have hd := (smooth_scalarMomentum hf i).hasDerivAt_translate x i 0
  rw [coordinateShift_zero,add_zero] at hd
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun t : ℝ => (D (x+coordinateShift i t)).re) _ 0 at h
  have he : (fun t : ℝ => (D (x+coordinateShift i t)).re) = fun _ => (0 : ℝ) :=
    funext fun _ => hre _
  rw [he] at h
  have hD : (coordinateDeriv i D x).re = 0 := h.unique (hasDerivAt_const 0 0)
  have hY : (scalarMomentum i D x).im = 0 := by simp [scalarMomentum,Complex.mul_im,hD]
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im,hY])

/-- The optical potential produced by the fixed density factor. -/
def layeredDensityPotential (σ : ℝ) (f : Cell → ℝ) (x : Cell) : ℝ :=
  -σ*(scalarMomentum 2 (scalarMomentum 2 (fun y => (f y : ℂ))) x).re/f x

theorem layeredDensityPotential_continuous (σ : ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    Continuous (layeredDensityPotential σ f) :=
  ((Complex.continuous_re.comp (smooth_scalarMomentum (smooth_scalarMomentum hf 2) 2).continuous).const_mul
    (-σ)).div (Complex.continuous_re.comp hf.continuous) (fun x => (hpos x).ne')

theorem layeredDensityPotential_depends_last (σ : ℝ) (f : Cell → ℝ)
    (hDep : ∀ x y : Cell, x 2 = y 2 → f x = f y) :
    ∀ x y : Cell, x 2 = y 2 → layeredDensityPotential σ f x = layeredDensityPotential σ f y := by
  intro x y hxy
  have h := momentum_depends_last (momentum_depends_last
    (fun x y h => congrArg Complex.ofReal (hDep x y h)) 2) 2 x y hxy
  simp only [layeredDensityPotential,h,hDep x y hxy]

/-- Remove matching density from the mass and the principal matrix.
A constant final column makes the correction depend only on the final
diagonal entry, even if other principal entries are variable. -/
theorem layeredDensity_present_iff_fixedPotential (B : Field)
    (hB : ∀ i j, Continuous fun x => B x i j)
    (hsym : ∀ x i j, B x i j = B x j i)
    (hcol : ∀ x i, B x i 2 = B 0 i 2)
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hpos : ∀ x, 0 < f x) (hDep : ∀ x y : Cell, x 2 = y 2 → f x = f y)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x^2) (k : Phase) (E : ℝ) :
    PresentWithPotential (fun x i j => ρ x*B x i j) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
      PresentWithPotential B
        (potentialOperator (layeredDensityPotential (B 0 2 2) f)
          (continuous_boundedPotential (layeredDensityPotential_continuous _ f hf hpos))) k E := by
  let D := scalarMomentum 2 (fun x => (f x : ℂ))
  let p (i : Fin 3) (x : Cell) := (B 0 i 2 : ℂ)*D x
  let V := layeredDensityPotential (B 0 2 2) f
  let hV : BoundedPotential V :=
    continuous_boundedPotential (layeredDensityPotential_continuous (B 0 2 2) f hf hpos)
  let A : Field := fun x i j => ρ x*B x i j
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  have hflo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hA : BoundedField A := continuous_boundedField fun i j => by
    change Continuous (fun x => ρ x*B x i j)
    simp_rw [hfρ]
    exact (hfc.pow 2).mul (hB i j)
  have hds : SmoothPeriodicScalar D := smooth_scalarMomentum hf 2
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) := contDiff_const.mul hds
  have hdDep := momentum_depends_last (fun x y h => congrArg Complex.ofReal (hDep x y h)) 2
  have hpDep (i : Fin 3) (x y : Cell) (h : x 2 = y 2) : p i x = p i y :=
    congrArg ((B 0 i 2 : ℂ)*·) (hdDep x y h)
  have hzero {i : Fin 3} (hi : i ≠ 2) :=
    momentum_zero_of_depends_last (fun x y h => congrArg Complex.ofReal (hDep x y h)) hi
  have hflux (i : Fin 3) (x : Cell) : scalarPhysicalFlux B f i x = p i x := by
    unfold scalarPhysicalFlux
    rw [Finset.sum_eq_single 2 (fun j _ hj => by rw [hzero hj,Pi.zero_apply,mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim),hcol]
  have hdiv (x : Cell) :
      ∑ i, scalarMomentum i (p i) x = (B 0 2 2 : ℂ)*scalarMomentum 2 D x := by
    rw [Finset.sum_eq_single 2 (fun i _ hi => by rw [momentum_zero_of_depends_last (hpDep i) hi,Pi.zero_apply])
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hd := ((hds.hasDerivAt_translate x 2 0).const_mul (B 0 2 2 : ℂ)).deriv
    change deriv (fun t : ℝ => (B 0 2 2 : ℂ)*D (x+coordinateShift 2 t)) 0 = _ at hd
    simp only [p,scalarMomentum,coordinateDeriv,hd,coordinateShift_zero,add_zero]
    ring
  have hVm (x : Cell) : (V x : ℂ) = -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
    rw [hdiv]
    simp only [V,layeredDensityPotential,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,
      D,momentum_twice_real f hf 2,neg_mul]
  obtain ⟨W,hW,hSymbol⟩ := variableScalar_congruence_with_symbol A B hA (continuous_boundedField hB)
    hsym f hf (hpos x₀) hflo (fun x i j => by simp only [A,hfρ,mul_comm]) p hp
    (fun i => Eventually.of_forall (hflux i)) Q 0
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q u x = (-(E : ℂ)*(ρ x : ℂ))*u x := by
    filter_upwards [potentialOperator_ae ρ hρ u,Lp.coeFn_smul (-(E : ℂ)) (potentialOperator ρ hρ u)] with x hx hsmul
    change Q u x = -(E : ℂ)*potentialOperator ρ hρ u x at hsmul
    rw [hsmul,hx,mul_assoc]
  let S : CellL2 →L[ℂ] CellL2 := ((-E : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hCorrection : W = potentialOperator V hV+S := by
    apply ContinuousLinearMap.ext
    intro u
    have h := hSymbol (fun x => -(E : ℂ)*(ρ x : ℂ)) hQ u
    have hs : S u = ((-E : ℝ) : ℂ) • u := by simp only [S,smul_apply,one_apply_eq_self]
    apply Lp.ext
    simp only [add_apply,hs]
    filter_upwards [h,potentialOperator_ae V hV u,
      Lp.coeFn_add (potentialOperator V hV u) (((-E : ℝ) : ℂ) • u),Lp.coeFn_smul (((-E : ℝ) : ℂ)) u] with x hx hv hadd hsmul
    change (potentialOperator V hV u+(((-E : ℝ) : ℂ) • u)) x = potentialOperator V hV u x + (((-E : ℝ) : ℂ) • u) x at hadd
    rw [hadd,hv,hsmul,hx,hVm,hfρ,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_zero,sub_zero]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
    field_simp
    ring
  have he := hW k
  rw [hCorrection] at he
  have hshift := presentWithPotential_shift_iff B (potentialOperator V hV) k E (-E)
  rw [add_neg_cancel] at hshift
  exact he.trans hshift

end PeriodicAcoustic.Class37
