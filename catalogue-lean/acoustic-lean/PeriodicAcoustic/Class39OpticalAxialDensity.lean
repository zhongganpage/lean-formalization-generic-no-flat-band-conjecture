import PeriodicAcoustic.Class37FixedDensityPotential

/-! A positive axial half-density produces a real scalar correction that
is linear in the axial principal coefficient and its first derivative. -/

noncomputable section

set_option maxHeartbeats 1300000

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

attribute [local instance] circleHaarMeasureSpace

/-- A function is axial when it is unchanged by every transverse
coordinate displacement. -/
def DependsOnlyOnAxial (f : Cell → ℝ) : Prop :=
  ∀ x y : Cell, x 0 = y 0 → f x = f y

private theorem realCoordinateDeriv_smooth {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv j f x : ℂ)) :=
  coordinateDeriv_ofReal f hf j ▸ hf.coordinateDerivative j

private theorem realCoordinateDeriv_translate {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => f (x+coordinateShift j t)) (realCoordinateDeriv j f x) 0 := by
  have h := hf.hasDerivAt_translate x j 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal f hf j] at h
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using hr

private theorem realCoordinateDeriv_mul_of_smooth {f g : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) (j : Fin 3) :
    realCoordinateDeriv j (fun y => f y*g y) x =
      realCoordinateDeriv j f x*g x+f x*realCoordinateDeriv j g x := by
  have h := ((realCoordinateDeriv_translate hf x j).mul (realCoordinateDeriv_translate hg x j)).deriv
  change deriv (fun t => f (x+coordinateShift j t)*g (x+coordinateShift j t)) 0 = _ at h
  simpa only [realCoordinateDeriv,coordinateShift_zero,add_zero] using h

private theorem realCoordinateDeriv_off_axial_zero {f : Cell → ℝ}
    (hf : DependsOnlyOnAxial f) (x : Cell) {j : Fin 3} (hj : j ≠ 0) :
    realCoordinateDeriv j f x = 0 := by
  have h : (fun t : ℝ => f (x+coordinateShift j t)) = fun _ => f x := by
    funext t
    exact hf _ _ (by simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)])
  simp [realCoordinateDeriv,h]

/-- The physical scalar potential after removing the matching mass factor
(f^2) by the positive half-density (f). -/
def axialDensityCorrection (a f : Cell → ℝ) (x : Cell) : ℝ :=
  (realCoordinateDeriv 0 a x*realCoordinateDeriv 0 f x+
    a x*realCoordinateDeriv 0 (realCoordinateDeriv 0 f) x)/f x

/-- The correction depends only on the value and first axial derivative
of the axial principal coefficient. -/
theorem axialDensityCorrection_eq_flux (a f : Cell → ℝ)
    (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    axialDensityCorrection a f x =
      realCoordinateDeriv 0 (fun y => a y*realCoordinateDeriv 0 f y) x/f x := by
  rw [axialDensityCorrection,realCoordinateDeriv_mul_of_smooth ha (realCoordinateDeriv_smooth hf 0)]

theorem axialDensityCorrection_sub (a b f : Cell → ℝ)
    (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hb : SmoothPeriodicScalar (fun x => (b x : ℂ))) (x : Cell) :
    axialDensityCorrection (a-b) f x = axialDensityCorrection a f x-axialDensityCorrection b f x := by
  have hder : realCoordinateDeriv 0 (a-b) x = realCoordinateDeriv 0 a x-realCoordinateDeriv 0 b x := by
    exact ((realCoordinateDeriv_translate ha x 0).sub (realCoordinateDeriv_translate hb x 0)).deriv
  rw [axialDensityCorrection,axialDensityCorrection,axialDensityCorrection,hder,Pi.sub_apply,← sub_div]
  congr 1
  ring

/-- The correction is a smooth bounded periodic scalar whenever the
original coefficient and positive half-density are smooth. -/
theorem axialDensityCorrection_smooth (a f : Cell → ℝ)
    (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    SmoothPeriodicScalar (fun x => (axialDensityCorrection a f x : ℂ)) := by
  have ha' := realCoordinateDeriv_smooth ha 0
  have hf' := realCoordinateDeriv_smooth hf 0
  have hf'' := realCoordinateDeriv_smooth hf' 0
  have hr (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
      ContDiff ℝ ∞ (fun y : Phase => u (torusProjection y)) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hu
  unfold SmoothPeriodicScalar
  apply Complex.ofRealCLM.contDiff.comp
  exact (((hr _ ha').mul (hr _ hf')).add ((hr _ ha).mul (hr _ hf''))).div (hr _ hf)
    (fun y => (hpos (torusProjection y)).ne')

private theorem scalarMomentum_imaginary_real (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    scalarMomentum 0 (fun y => -Complex.I*(g y : ℂ)) x =
      -(realCoordinateDeriv 0 g x : ℂ) := by
  have h := ((hg.hasDerivAt_translate x 0 0).const_mul (-Complex.I)).deriv
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal g hg 0] at h
  change coordinateDeriv 0 (fun y => -Complex.I*(g y : ℂ)) x = _ at h
  rw [scalarMomentum,h,← mul_assoc,neg_mul_neg,← pow_two,Complex.I_sq,neg_one_mul]

/-- An axial half-density cancels the weight on the principal form and
mass without introducing a transverse derivative of the coefficient.
The axial column is the only column used by the product rule. -/
theorem axialDensity_present_iff_fixedPotential
    (B : Field) (hB : ∀ i j, Continuous (fun x => B x i j))
    (hSym : ∀ x i j, B x i j = B x j i)
    (a f : Cell → ℝ) (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hax : DependsOnlyOnAxial f)
    (hpos : ∀ x, 0 < f x) (hcol : ∀ x i, B x i 0 = if i = 0 then a x else 0)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x^2) :
    let V := axialDensityCorrection a f
    let hV := continuous_boundedPotential (Complex.continuous_re.comp
      (axialDensityCorrection_smooth a f ha hf hpos).continuous)
    ∀ (k : Phase) (E : ℝ),
      PresentWithPotential (fun x i j => ρ x*B x i j) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
        PresentWithPotential B (potentialOperator V hV) k E := by
  dsimp only
  intro k E
  let V := axialDensityCorrection a f
  let hV : BoundedPotential V := continuous_boundedPotential
    (Complex.continuous_re.comp (axialDensityCorrection_smooth a f ha hf hpos).continuous)
  let C : Field := fun x i j => ρ x*B x i j
  let Q := -(E : ℂ) • potentialOperator ρ hρ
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
    rw [hadd,hv,hsmul,hx,hsymbol,hfρ,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_zero,sub_zero]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
    field_simp
    ring
  have he := hW k
  rw [hCorrection] at he
  have hshift := presentWithPotential_shift_iff B (potentialOperator V hV) k E (-E)
  rw [add_neg_cancel] at hshift
  exact he.trans hshift

end PeriodicAcoustic.Class39

