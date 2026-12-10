import PeriodicAcoustic.Class39TransverseCoordinatePotential
import PeriodicAcoustic.Class39OpticalFixedPotential

/-! The transverse half-density leaves the residual constant slope in
the principal field. Its extra scalar term remains the same as at zero slope. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Matrix

namespace PeriodicAcoustic.Class40

open Class37 Class39 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem transverse_scalarMomentum {f : Cell → ℂ} (hf : TransverseFunction f) (i : Fin 3) :
    TransverseFunction (scalarMomentum i f) := by
  intro x y h
  have he : (fun t : ℝ => f (x+coordinateShift i t)) = fun t => f (y+coordinateShift i t) := by
    funext t
    apply hf
    intro j hj
    simp only [Pi.add_apply,h j hj]
  simp only [scalarMomentum,coordinateDeriv,he]

private theorem transverse_scalarMomentum_zero {f : Cell → ℂ} (hf : TransverseFunction f) :
    scalarMomentum 0 f = 0 := by
  funext x
  have he : (fun t : ℝ => f (x+coordinateShift 0 t)) = fun _ => f x := by
    funext t
    apply hf
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  simp [scalarMomentum,coordinateDeriv,he]

private theorem constant_flux_transverse (B : Fin 3 → Fin 3 → ℝ) {f : Cell → ℝ}
    (hf : TransverseFunction f) (i : Fin 3) : TransverseFunction (scalarPhysicalFlux (fun _ => B) f i) := by
  intro x y h
  unfold scalarPhysicalFlux
  apply Finset.sum_congr rfl
  intro j _
  rw [transverse_scalarMomentum (fun u v h => congrArg Complex.ofReal (hf u v h)) j x y h]

/-- The constant matrix of a purely horizontal tensor with slope c. -/
def constantSlopeMatrix (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  stationaryField 0 (fun _ => C) c 0

/-- Its transverse submatrix is still the given C. -/
theorem constantSlopeMatrix_succ_succ (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase)
    (i j : Fin 2) : constantSlopeMatrix C c i.succ j.succ = C i j := by
  simp only [constantSlopeMatrix,stationaryField,Pi.zero_apply,ite_self,zero_add,horizontalLift,
    Fin.cases_succ,ite_mul,mul_ite,mul_zero,zero_mul,one_mul,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- The full flux from a transverse half-density ignores the varying
axial stiffness, since the axial derivative of the half-density vanishes. -/
theorem stationarySlope_transverseDensity_flux
    (a : Cell → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase)
    (f : Cell → ℝ) (hf : TransverseFunction f) (i : Fin 3) :
    scalarPhysicalFlux (stationaryField a (fun _ => C) c) f i =
      scalarPhysicalFlux (fun _ => constantSlopeMatrix C c) f i := by
  funext x
  unfold scalarPhysicalFlux
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [transverse_scalarMomentum_zero (fun u v h => congrArg Complex.ofReal (hf u v h))]
    simp only [Pi.zero_apply,mul_zero]
  · simp only [stationaryField,constantSlopeMatrix,Fin.succ_ne_zero,and_false,ite_false,zero_add,Pi.zero_apply,ite_self]

/-- The axial component of the constant-slope flux has zero axial
derivative. The other two components equal the unsheared flux. -/
theorem slopeDensity_divergence_eq_padded
    (C : Matrix (Fin 2) (Fin 2) ℝ) (c : TransversePhase) (f : Cell → ℝ) (hf : TransverseFunction f)
    (x : Cell) :
    (∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => paddedTransverseMatrix 0 C) f i) x) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => constantSlopeMatrix C c) f i) x := by
  have h₀ := transverse_scalarMomentum_zero (fun u v h => congrArg Complex.ofReal (hf u v h))
  have hFlux (i : Fin 2) :
      scalarPhysicalFlux (fun _ => paddedTransverseMatrix 0 C) f i.succ =
        scalarPhysicalFlux (fun _ => constantSlopeMatrix C c) f i.succ := by
    funext y
    unfold scalarPhysicalFlux
    apply Finset.sum_congr rfl
    intro j _
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [h₀,Pi.zero_apply,mul_zero]
    · simp only [paddedTransverseMatrix_succ_succ,constantSlopeMatrix_succ_succ]
  apply Finset.sum_congr rfl
  intro i _
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [transverse_scalarMomentum_zero (constant_flux_transverse (paddedTransverseMatrix 0 C) hf 0),
        transverse_scalarMomentum_zero (constant_flux_transverse (constantSlopeMatrix C c) hf 0)]
  · rw [hFlux j]

private theorem constantFlux_divergence_real (B : Fin 3 → Fin 3 → ℝ) (f : Cell → ℝ)
    (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) (x : Cell) :
    ((∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x).re : ℂ) =
      ∑ i, scalarMomentum i (scalarPhysicalFlux (fun _ => B) f i) x := by
  let p := scalarPhysicalFlux (fun _ => B) f
  have hp (i : Fin 3) := smooth_scalarPhysicalFlux (fun _ => B) f (fun _ _ => contDiff_const) hf i
  have hre (i : Fin 3) (x : Cell) : (p i x).re = 0 := by
    simp only [p,scalarPhysicalFlux,Complex.re_sum,scalarMomentum,coordinateDeriv_ofReal f hf,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,neg_zero,zero_mul,mul_zero,sub_self,Finset.sum_const_zero]
  have hD (i : Fin 3) : (coordinateDeriv i (p i) x).re = 0 := by
    have hh := (hp i).hasDerivAt_translate x i 0
    rw [coordinateShift_zero,add_zero] at hh
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh
    have hc : (fun t : ℝ => (p i (x+coordinateShift i t)).re) = fun _ => (0 : ℝ) :=
      funext fun t => hre i _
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

set_option maxHeartbeats 900000 in
/-- The full weighted three-dimensional fibre becomes the same
unweighted principal tensor with a fixed transverse scalar potential. -/
theorem stationarySlope_transverseDensity_present_iff_fixedPotential
    (a : Cell → ℝ) (ha : Continuous a)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (c : TransversePhase) (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hft : TransverseFunction f) (hpos : ∀ x, 0 < f x)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x ^ 2)
    (k : Phase) (E : ℝ) :
    let B := stationaryField a (fun _ => C) c
    let V := constantDensityPotential (paddedTransverseMatrix 0 C) f
    let hV := continuous_boundedPotential
      (constantDensityPotential_continuous (paddedTransverseMatrix 0 C) f hf hpos)
    PresentWithPotential (fun x i j => ρ x*B x i j) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
      PresentWithPotential B (potentialOperator V hV) k E := by
  dsimp only
  let B := stationaryField a (fun _ => C) c
  let B₀ := paddedTransverseMatrix 0 C
  let V := constantDensityPotential B₀ f
  let hV := continuous_boundedPotential (constantDensityPotential_continuous B₀ f hf hpos)
  let Bc := constantSlopeMatrix C c
  let p := scalarPhysicalFlux (fun _ => Bc) f
  let A : Field := fun x i j => ρ x*B x i j
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hB := stationaryField_continuous a (fun _ => C) c ha (fun _ _ => continuous_const)
  have hSym := stationaryField_symmetric a (fun _ => C) c (fun _ => hCsym)
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) :=
    smooth_scalarPhysicalFlux (fun _ => Bc) f (fun _ _ => contDiff_const) hf i
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  have hlo : ∀ᵐ x ∂(volume : Measure Cell), f x₀ ≤ f x := Eventually.of_forall fun x => hmin (mem_univ x)
  have hA : BoundedField A := continuous_boundedField fun i j => by
    change Continuous (fun x => ρ x*B x i j)
    simp_rw [hfρ]
    exact (hfc.pow 2).mul (hB i j)
  obtain ⟨W,hW,hSymbol⟩ := variableScalar_congruence_with_symbol A B hA (continuous_boundedField hB)
    hSym f hf (hpos x₀) hlo (fun x i j => by simp only [A,hfρ,mul_comm]) p hp
    (fun i => (stationarySlope_transverseDensity_flux a C c f hft i).eventuallyEq) Q 0
  have hQ (u : CellL2) : ∀ᵐ x ∂(volume : Measure Cell), Q u x = (-(E : ℂ)*(ρ x : ℂ))*u x := by
    filter_upwards [potentialOperator_ae ρ hρ u,Lp.coeFn_smul (-(E : ℂ)) (potentialOperator ρ hρ u)] with x hx hsmul
    change Q u x = -(E : ℂ)*potentialOperator ρ hρ u x at hsmul
    rw [hsmul,hx,mul_assoc]
  let S : CellL2 →L[ℂ] CellL2 := ((-E : ℝ) : ℂ) • (1 : CellL2 →L[ℂ] CellL2)
  have hCorrection : W = potentialOperator V hV+S := by
    ext1 u
    have he := hSymbol (fun x => -(E : ℂ)*(ρ x : ℂ)) hQ u
    have hs : S u = ((-E : ℝ) : ℂ) • u := by simp only [S,smul_apply,one_apply_eq_self]
    apply Lp.ext
    simp only [add_apply,hs]
    filter_upwards [he,potentialOperator_ae V hV u,
      Lp.coeFn_add (potentialOperator V hV u) (((-E : ℝ) : ℂ) • u),
      Lp.coeFn_smul (((-E : ℝ) : ℂ)) u] with x hx hv hadd hsmul
    change (potentialOperator V hV u+(((-E : ℝ) : ℂ) • u)) x =
      potentialOperator V hV u x + (((-E : ℝ) : ℂ) • u) x at hadd
    have hvEq : (V x : ℂ) = -(∑ i, scalarMomentum i (p i) x)/(f x : ℂ) := by
      simp only [V,constantDensityPotential,Complex.ofReal_div,Complex.ofReal_neg,
        constantFlux_divergence_real B₀ f hf x]
      exact congrArg (fun z : ℂ => -z/(f x : ℂ)) (slopeDensity_divergence_eq_padded C c f hft x)
    rw [hadd,hv,hsmul,hx,hvEq,hfρ,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_zero,sub_zero]
    simp only [Pi.smul_apply,smul_eq_mul]
    have hn : (f x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
    field_simp
    ring
  have hpre := hW k
  rw [hCorrection] at hpre
  have hshift := presentWithPotential_shift_iff B (potentialOperator V hV) k E (-E)
  rw [add_neg_cancel] at hshift
  exact hpre.trans hshift


end PeriodicAcoustic.Class40

