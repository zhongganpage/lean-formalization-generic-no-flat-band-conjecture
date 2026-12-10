import PeriodicAcoustic.Class39OpticalPotentialTransport

/-! The positive axial half-density cancels the inverse Jacobian in both
the ordinary mass and any bounded potential pairing. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

attribute [local instance] circleHaarMeasureSpace

private theorem realCoordinateDeriv_smooth {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv j f x : ℂ)) :=
  coordinateDeriv_ofReal f hf j ▸ hf.coordinateDerivative j

private theorem realCoordinateDeriv_off_axial_zero {f : Cell → ℝ}
    (hf : DependsOnlyOnAxial f) (x : Cell) {j : Fin 3} (hj : j ≠ 0) :
    realCoordinateDeriv j f x = 0 := by
  have h : (fun t : ℝ => f (x+coordinateShift j t)) = fun _ => f x := by
    funext t
    exact hf _ _ (by simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)])
  simp [realCoordinateDeriv,h]

private theorem scalarMomentum_imaginary_real (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    scalarMomentum 0 (fun y => -Complex.I*(g y : ℂ)) x =
      -(realCoordinateDeriv 0 g x : ℂ) := by
  have h := ((hg.hasDerivAt_translate x 0 0).const_mul (-Complex.I)).deriv
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal g hg 0] at h
  change coordinateDeriv 0 (fun y => -Complex.I*(g y : ℂ)) x = _ at h
  rw [scalarMomentum,h,← mul_assoc,neg_mul_neg,← pow_two,Complex.I_sq,neg_one_mul]


set_option maxHeartbeats 1300000 in
/-- Density normalization retains a preexisting bounded potential and adds
only the axial product-rule correction. -/
theorem axialDensity_present_iff_addedPotential
    (B : Field) (hB : ∀ i j, Continuous (fun x => B x i j))
    (hSym : ∀ x i j, B x i j = B x j i)
    (a f : Cell → ℝ) (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hax : DependsOnlyOnAxial f)
    (hpos : ∀ x, 0 < f x) (hcol : ∀ x i, B x i 0 = if i = 0 then a x else 0)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x^2)
    (V₀ : Cell → ℝ) (hV₀ : BoundedPotential V₀) :
    let V := axialDensityCorrection a f
    let hV := continuous_boundedPotential (Complex.continuous_re.comp
      (axialDensityCorrection_smooth a f ha hf hpos).continuous)
    ∀ (k : Phase) (E : ℝ),
      PresentWithPotential (fun x i j => ρ x*B x i j) ((potentialOperator ρ hρ).comp (potentialOperator V₀ hV₀ - (E : ℂ) • 1)) k 0 ↔
        PresentWithPotential B (potentialOperator V hV+potentialOperator V₀ hV₀) k E := by
  dsimp only
  intro k E
  let V := axialDensityCorrection a f
  let hV : BoundedPotential V := continuous_boundedPotential
    (Complex.continuous_re.comp (axialDensityCorrection_smooth a f ha hf hpos).continuous)
  let C : Field := fun x i j => ρ x*B x i j
  let Z := potentialOperator V₀ hV₀
  let Q := (potentialOperator ρ hρ).comp (Z - (E : ℂ) • 1)
  let g : Cell → ℝ := fun x => a x*realCoordinateDeriv 0 f x
  have hg : SmoothPeriodicScalar (fun x => (g x : ℂ)) := by
    simp only [g,Complex.ofReal_mul]
    exact ha.mul (realCoordinateDeriv_smooth hf 0)
  let p (i : Fin 3) (x : Cell) := if i = 0 then -Complex.I*(g x : ℂ) else 0
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) := by
    by_cases hi : i = 0
    · change ContDiff ℝ ∞ (fun y : Phase => p i (torusProjection y))
      simp only [p,hi,ite_true]
      exact contDiff_const.mul hg
    · simpa only [p,hi,ite_false] using
        (show SmoothPeriodicScalar (fun _ : Cell => (0 : ℂ)) from contDiff_const)
  have hz (i : Fin 3) (hi : i ≠ 0) (x : Cell) :
      scalarMomentum i (fun y => (f y : ℂ)) x = 0 := by
    rw [scalarMomentum,coordinateDeriv_ofReal f hf i]
    change -Complex.I*(realCoordinateDeriv i f x : ℂ) = 0
    simp [realCoordinateDeriv_off_axial_zero hax x hi]
  have hflux (i : Fin 3) (x : Cell) : scalarPhysicalFlux B f i x = p i x := by
    unfold scalarPhysicalFlux
    rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [hz j hj x,mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim),hcol]
    by_cases hi : i = 0
    · simp only [p,g,hi,ite_true,scalarMomentum,coordinateDeriv_ofReal f hf 0,Complex.ofReal_mul]
      ring
    · simp [p,hi]
  have hsymbol (x : Cell) : (V x : ℂ) = -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
    rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [p,hi,scalarMomentum,coordinateDeriv])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [p,ite_true,scalarMomentum_imaginary_real g hg,neg_neg,
      V,axialDensityCorrection_eq_flux a f ha hf,Complex.ofReal_div,g]
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  have hflo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hC : BoundedField C := continuous_boundedField fun i j => by
    change Continuous (fun x => ρ x*B x i j)
    simp_rw [hfρ]
    exact (hfc.pow 2).mul (hB i j)
  obtain ⟨W,hW,hSymbol⟩ := variableScalar_congruence_with_symbol C B hC (continuous_boundedField hB)
    hSym f hf (hpos x₀) hflo (fun x i j => by simp only [C,hfρ,mul_comm]) p hp
    (fun i => Eventually.of_forall (hflux i)) Q 0
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell),
      Q u x = ((ρ x : ℂ)*((V₀ x : ℂ)-(E : ℂ)))*u x := by
    filter_upwards [potentialOperator_ae ρ hρ (Z u - (E : ℂ) • u),
      potentialOperator_ae V₀ hV₀ u, Lp.coeFn_sub (Z u) ((E : ℂ) • u),
      Lp.coeFn_smul (E : ℂ) u] with x hρx hVx hsub hsmul
    change (Z u - (E : ℂ) • u) x = Z u x - ((E : ℂ) • u) x at hsub
    change Z u x = (V₀ x : ℂ)*u x at hVx
    change ((potentialOperator ρ hρ) (Z u - (E : ℂ) • u)) x = _
    rw [hρx, hsub, hVx, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let P := potentialOperator V hV + Z
  let S : CellL2 →L[ℂ] CellL2 := ((-E : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hCorrection : W = P+S := by
    apply ContinuousLinearMap.ext
    intro u
    have h := hSymbol (fun x => (ρ x : ℂ)*((V₀ x : ℂ)-(E : ℂ))) hQ u
    have hs : S u = ((-E : ℝ) : ℂ) • u := by simp only [S,smul_apply,one_apply_eq_self]
    apply Lp.ext
    simp only [add_apply,hs]
    filter_upwards [h,potentialOperator_ae V hV u,potentialOperator_ae V₀ hV₀ u,
      Lp.coeFn_add (potentialOperator V hV u) (Z u),
      Lp.coeFn_add (potentialOperator V hV u+Z u) (((-E : ℝ) : ℂ) • u),
      Lp.coeFn_smul (((-E : ℝ) : ℂ)) u] with x hx hv hz hpadd hadd hsmul
    change (potentialOperator V hV u+Z u) x = potentialOperator V hV u x + Z u x at hpadd
    change (potentialOperator V hV u+Z u+(((-E : ℝ) : ℂ) • u)) x =
      (potentialOperator V hV u+Z u) x + (((-E : ℝ) : ℂ) • u) x at hadd
    change Z u x = (V₀ x : ℂ)*u x at hz
    change W u x = (potentialOperator V hV u+Z u+(((-E : ℝ) : ℂ) • u)) x
    rw [hadd,hpadd,hv,hz,hsmul,hx,hsymbol,hfρ,Complex.ofReal_pow,Complex.ofReal_neg,
      Complex.ofReal_zero,sub_zero]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
    field_simp
    ring
  have he := hW k
  rw [hCorrection] at he
  have hshift := presentWithPotential_shift_iff B P k E (-E)
  rw [add_neg_cancel] at hshift
  exact he.trans hshift

end PeriodicAcoustic.Class39

