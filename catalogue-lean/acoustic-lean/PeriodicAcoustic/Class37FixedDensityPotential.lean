import PeriodicAcoustic.VariableScalarConductivity
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Cancelling a matching positive density in the principal form and
mass gives one ordinary Schrödinger potential for every spectral value. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class37

attribute [local instance] circleHaarMeasureSpace

/-- The scalar correction after removing a mass density `f²` from both
the principal form and the mass pairing. -/
def constantDensityPotential (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ) (x : Cell) : ℝ :=
  -(∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x).re / f x

private theorem smooth_constantScalarPhysicalFlux (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (i : Fin 3) :
    SmoothPeriodicScalar (scalarPhysicalFlux (fun _ => B) f i) :=
  smooth_scalarPhysicalFlux (fun _ => B) f (fun _ _ => by
    unfold SmoothPeriodicScalar
    exact contDiff_const) hf i

theorem constantDensityPotential_continuous (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x) :
    Continuous (constantDensityPotential B f) := by
  let p := scalarPhysicalFlux (fun _ => B) f
  have hc : Continuous (fun x => ∑ i, scalarMomentum i (p i) x) :=
    continuous_finsetSum _ fun i _ => (smooth_scalarMomentum (smooth_constantScalarPhysicalFlux B f hf i) i).continuous
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  exact (Complex.continuous_re.comp hc).neg.div hfc (fun x => (hpos x).ne')

private theorem constantScalarFlux_divergence_real (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    ((∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x).re : ℂ) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x := by
  let p := scalarPhysicalFlux (fun _ => B) f
  have hp (i : Fin 3) := smooth_constantScalarPhysicalFlux B f hf i
  have hre (i : Fin 3) (x : Cell) : (p i x).re = 0 := by
    simp only [p,scalarPhysicalFlux,Complex.re_sum,scalarMomentum,coordinateDeriv_ofReal f hf,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,neg_zero,zero_mul,mul_zero,sub_self,Finset.sum_const_zero]
  have hD (i : Fin 3) : (coordinateDeriv i (p i) x).re = 0 := by
    have h := (hp i).hasDerivAt_translate x i 0
    rw [coordinateShift_zero,add_zero] at h
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
    have hc : (fun t : ℝ => (p i (x+coordinateShift i t)).re) = fun _ => (0 : ℝ) := funext fun t => hre i _
    change HasDerivAt (fun t : ℝ => (p i (x+coordinateShift i t)).re) _ 0 at hr
    rw [hc] at hr
    exact hr.unique (hasDerivAt_const 0 0)
  have him (i : Fin 3) : (scalarMomentum i (p i) x).im = 0 := by
    simp [scalarMomentum,Complex.mul_im,hD i]
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im,Complex.im_sum]
    change 0 = ∑ i, (scalarMomentum i (p i) x).im
    simp only [him,Finset.sum_const_zero]

/-- A principal coefficient `ρ B` and mass `ρ` give a weak fibre
equivalent to the constant matrix `B` with a fixed real potential.
The phase and spectral value are both retained. -/
theorem constantDensity_present_iff_fixedPotential
    (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (hpos : ∀ x, 0 < f x)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x ^ 2) (k : Phase) (E : ℝ) :
    PresentWithPotential (fun x i j => ρ x*B i j) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
      PresentWithPotential (constantTensor B hB).field
        (potentialOperator (constantDensityPotential B f)
          (continuous_boundedPotential (constantDensityPotential_continuous B f hf hpos))) k E := by
  let V := constantDensityPotential B f
  let hV := continuous_boundedPotential (constantDensityPotential_continuous B f hf hpos)
  let p := scalarPhysicalFlux (fun _ => B) f
  let C : Field := fun x i j => ρ x*B i j
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty) hfc.continuousOn
  have hflo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hC : BoundedField C := continuous_boundedField fun i j => by
    change Continuous (fun x => ρ x*B i j)
    simp_rw [hfρ]
    exact (hfc.pow 2).mul continuous_const
  obtain ⟨W,hW,hSymbol⟩ := variableScalar_congruence_with_symbol C (fun _ => B) hC
    (continuous_boundedField (fun _ _ => continuous_const)) (fun _ => hB) f hf (hpos x₀) hflo
    (fun x i j => by simp only [C,hfρ,mul_comm]) p (smooth_constantScalarPhysicalFlux B f hf)
    (fun _ => EventuallyEq.rfl) Q 0
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q u x = (-(E : ℂ)*(ρ x : ℂ))*u x := by
    filter_upwards [potentialOperator_ae ρ hρ u,Lp.coeFn_smul (-(E : ℂ)) (potentialOperator ρ hρ u)] with x hx hsmul
    change Q u x = -(E : ℂ)*potentialOperator ρ hρ u x at hsmul
    rw [hsmul,hx,mul_assoc]
  let S : CellL2 →L[ℂ] CellL2 := ((-E : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hCorrection : W = potentialOperator V hV+S := by
    apply ContinuousLinearMap.ext
    intro u
    have h := hSymbol (fun x => -(E : ℂ)*(ρ x : ℂ)) hQ u
    have hs : S u = ((-E : ℝ) : ℂ) • u := by
      simp only [S,smul_apply,one_apply_eq_self]
    apply Lp.ext
    simp only [add_apply,hs]
    filter_upwards [h,potentialOperator_ae V hV u,
      Lp.coeFn_add (potentialOperator V hV u) (((-E : ℝ) : ℂ) • u),Lp.coeFn_smul (((-E : ℝ) : ℂ)) u] with x hx hv hadd hsmul
    change (potentialOperator V hV u+(((-E : ℝ) : ℂ) • u)) x = potentialOperator V hV u x + (((-E : ℝ) : ℂ) • u) x at hadd
    rw [hadd,hv,hsmul,hx]
    have hp (x : Cell) : (V x : ℂ) = -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
      simp only [V,constantDensityPotential,Complex.ofReal_div,Complex.ofReal_neg,
        constantScalarFlux_divergence_real B f hf x]
      rfl
    rw [hp,hfρ,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_zero,sub_zero]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := by exact_mod_cast (hpos x).ne'
    field_simp
    ring
  have he := hW k
  have hfield : (fun _ : Cell => B) = (constantTensor B hB).field := by
    funext x i j
    exact (constantTensor_field B hB x i j).symm
  rw [hCorrection,hfield] at he
  have hshift := presentWithPotential_shift_iff (constantTensor B hB).field (potentialOperator V hV) k E (-E)
  rw [add_neg_cancel] at hshift
  exact he.trans hshift

end PeriodicAcoustic.Class37
