import PeriodicAcoustic.Class39OpticalAxialDensity

/-! Removal of a density whose gradient uses a single coordinate.
Only the corresponding principal entry needs derivatives in the
product-rule correction. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

attribute [local instance] circleHaarMeasureSpace

private theorem realCoordinateDeriv_smooth {f : Cell → ℝ}
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (j : Fin 3) :
    SmoothPeriodicScalar (fun x => (realCoordinateDeriv j f x : ℂ)) :=
  coordinateDeriv_ofReal f hf j ▸ hf.coordinateDerivative j

/-- The real product-rule correction for a half-density along coordinate `j`. -/
def directionalDensityCorrection (j : Fin 3) (a f : Cell → ℝ) (x : Cell) : ℝ :=
  realCoordinateDeriv j (fun y => a y*realCoordinateDeriv j f y) x / f x

theorem directionalDensityCorrection_smooth (j : Fin 3) (a f : Cell → ℝ)
    (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    SmoothPeriodicScalar (fun x => (directionalDensityCorrection j a f x : ℂ)) := by
  have hg : SmoothPeriodicScalar (fun x => (a x*realCoordinateDeriv j f x : ℝ)) := by
    change ContDiff ℝ ∞ (fun y : Phase =>
      ((a (torusProjection y)*realCoordinateDeriv j f (torusProjection y) : ℝ) : ℂ))
    simpa only [Function.comp_def, Complex.ofReal_mul] using ha.mul (realCoordinateDeriv_smooth hf j)
  have h := realCoordinateDeriv_smooth hg j
  have hr (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
      ContDiff ℝ ∞ (fun y : Phase => u (torusProjection y)) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.contDiff.comp hu
  exact Complex.ofRealCLM.contDiff.comp ((hr _ h).div (hr _ hf) (fun y => (hpos (torusProjection y)).ne'))

/-- A multiplier unchanged by translations in the differentiation
direction factors out of the density correction. -/
theorem directionalDensityCorrection_mul (j : Fin 3) (b a f : Cell → ℝ)
    (hb : ∀ x t, b (x+coordinateShift j t) = b x) (x : Cell) :
    directionalDensityCorrection j (b*a) f x = b x*directionalDensityCorrection j a f x := by
  have he : (fun t : ℝ =>
      (b*a) (x+coordinateShift j t)*realCoordinateDeriv j f (x+coordinateShift j t)) =
      fun t => b x*(a (x+coordinateShift j t)*realCoordinateDeriv j f (x+coordinateShift j t)) := by
    funext t
    simp [hb, mul_assoc]
  change deriv (fun t : ℝ => (b*a) (x+coordinateShift j t)*
      realCoordinateDeriv j f (x+coordinateShift j t)) 0 / f x =
    b x*(deriv (fun t : ℝ => a (x+coordinateShift j t)*
      realCoordinateDeriv j f (x+coordinateShift j t)) 0 / f x)
  rw [he, deriv_const_mul_field, mul_div_assoc]

private theorem scalarMomentum_imaginary_real (j : Fin 3) (g : Cell → ℝ)
    (hg : SmoothPeriodicScalar (fun x => (g x : ℂ))) (x : Cell) :
    scalarMomentum j (fun y => -Complex.I*(g y : ℂ)) x =
      -(realCoordinateDeriv j g x : ℂ) := by
  have h := ((hg.hasDerivAt_translate x j 0).const_mul (-Complex.I)).deriv
  rw [coordinateShift_zero, add_zero, coordinateDeriv_ofReal g hg j] at h
  change coordinateDeriv j (fun y => -Complex.I*(g y : ℂ)) x = _ at h
  rw [scalarMomentum, h, ← mul_assoc, neg_mul_neg, ← pow_two, Complex.I_sq, neg_one_mul]

set_option maxHeartbeats 1000000 in
/-- Density removal for a single coordinate with no mixed principal
entry in its column. No derivatives of the other principal entries are
required. -/
theorem directionalDensity_present_iff_fixedPotential
    (j : Fin 3) (B : Field) (hB : ∀ i l, Continuous (fun x => B x i l))
    (hSym : ∀ x i l, B x i l = B x l i)
    (a f : Cell → ℝ) (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hDir : ∀ x y : Cell, x j = y j → f x = f y)
    (hpos : ∀ x, 0 < f x) (hcol : ∀ x i, B x i j = if i = j then a x else 0)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x^2) :
    let V := directionalDensityCorrection j a f
    let hV := continuous_boundedPotential (Complex.continuous_re.comp
      (directionalDensityCorrection_smooth j a f ha hf hpos).continuous)
    ∀ (k : Phase) (E : ℝ),
      PresentWithPotential (fun x i l => ρ x*B x i l) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
        PresentWithPotential B (potentialOperator V hV) k E := by
  dsimp only
  intro k E
  let V := directionalDensityCorrection j a f
  let hV : BoundedPotential V := continuous_boundedPotential
    (Complex.continuous_re.comp (directionalDensityCorrection_smooth j a f ha hf hpos).continuous)
  let A : Field := fun x i l => ρ x*B x i l
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  let g (x : Cell) := a x*realCoordinateDeriv j f x
  have hg : SmoothPeriodicScalar (fun x => (g x : ℂ)) := by
    change ContDiff ℝ ∞ (fun y : Phase => (g (torusProjection y) : ℂ))
    simpa only [g, Function.comp_def, Complex.ofReal_mul] using ha.mul (realCoordinateDeriv_smooth hf j)
  let p (i : Fin 3) (x : Cell) := if i = j then -Complex.I*(g x : ℂ) else 0
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) := by
    by_cases hi : i = j
    · change ContDiff ℝ ∞ (fun y : Phase => p i (torusProjection y))
      simp only [p, hi, ite_true]
      exact contDiff_const.mul hg
    · simpa only [p, hi, ite_false] using
        (show SmoothPeriodicScalar (fun _ : Cell => (0 : ℂ)) from contDiff_const)
  have hz (i : Fin 3) (hi : i ≠ j) (x : Cell) :
      scalarMomentum i (fun y => (f y : ℂ)) x = 0 := by
    have he : (fun t : ℝ => f (x+coordinateShift i t)) = fun _ => f x := by
      funext t
      exact hDir _ _ (by simp [coordinateShift, Pi.single_eq_of_ne (Ne.symm hi)])
    rw [scalarMomentum, coordinateDeriv_ofReal f hf i]
    simp [realCoordinateDeriv, he]
  have hflux (i : Fin 3) (x : Cell) : scalarPhysicalFlux B f i x = p i x := by
    unfold scalarPhysicalFlux
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [hz l hl x,mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), hcol]
    by_cases hi : i = j
    · simp only [p, g, hi, ite_true, scalarMomentum, coordinateDeriv_ofReal f hf j, Complex.ofReal_mul]
      ring
    · simp [p, hi]
  have hsymbol (x : Cell) : (V x : ℂ) = -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [p, hi, scalarMomentum, coordinateDeriv])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [p, ite_true, scalarMomentum_imaginary_real j g hg, neg_neg,
      V, directionalDensityCorrection, Complex.ofReal_div, g]
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hflo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hA : BoundedField A := continuous_boundedField fun i l => by
    change Continuous (fun x => ρ x*B x i l)
    simp_rw [hfρ]
    exact (hfc.pow 2).mul (hB i l)
  obtain ⟨W, hW, hSymbol⟩ := variableScalar_congruence_with_symbol A B hA (continuous_boundedField hB)
    hSym f hf (hpos x₀) hflo (fun x i l => by simp only [A, hfρ, mul_comm]) p hp
    (fun i => Eventually.of_forall (hflux i)) Q 0
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q u x = (-(E : ℂ)*(ρ x : ℂ))*u x := by
    filter_upwards [potentialOperator_ae ρ hρ u,Lp.coeFn_smul (-(E : ℂ)) (potentialOperator ρ hρ u)] with x hx hsmul
    change Q u x = -(E : ℂ)*potentialOperator ρ hρ u x at hsmul
    rw [hsmul, hx, mul_assoc]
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
    change (potentialOperator V hV u+(((-E : ℝ) : ℂ) • u)) x =
      potentialOperator V hV u x + (((-E : ℝ) : ℂ) • u) x at hadd
    rw [hadd, hv, hsmul, hx, hsymbol, hfρ, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_zero, sub_zero]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
    field_simp
    ring
  have he := hW k
  rw [hCorrection] at he
  have hshift := presentWithPotential_shift_iff B (potentialOperator V hV) k E (-E)
  rw [add_neg_cancel] at hshift
  exact he.trans hshift

end PeriodicAcoustic.Class44

