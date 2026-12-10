import PeriodicAcoustic.Class39TransverseCoordinateTransport
import PeriodicAcoustic.Class37TransverseCoordinateThinBand

/-! Removing the common transverse density creates one fixed potential
that is independent of the possibly varying axial profile. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem scalarMomentum_axial_eq_zero {f : Cell → ℝ} (hf : TransverseFunction f) :
    scalarMomentum 0 (fun x => (f x : ℂ)) = 0 := by
  funext x
  have he : (fun t : ℝ => (f (x+coordinateShift 0 t) : ℂ)) = fun _ => (f x : ℂ) := by
    funext t
    congr 1
    apply hf
    intro j hj
    simp [coordinateShift,Pi.single_eq_of_ne hj]
  simp [scalarMomentum,coordinateDeriv,he]

/-- The density flux uses only the constant transverse block, since
the half-density has zero axial derivative. -/
theorem transverseDensity_stationary_flux
    (a : Cell → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (f : Cell → ℝ) (hf : TransverseFunction f) (i : Fin 3) :
    scalarPhysicalFlux (stationaryField a (fun _ => C) 0) f i =
      scalarPhysicalFlux (fun _ => paddedTransverseMatrix 0 C) f i := by
  funext x
  unfold scalarPhysicalFlux
  apply Finset.sum_congr rfl
  intro j _
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [scalarMomentum_axial_eq_zero hf]
    simp
  · change (paddedTransverseMatrix (a x) C i j.succ : ℂ) *
      scalarMomentum j.succ (fun x => (f x : ℂ)) x =
      (paddedTransverseMatrix 0 C i j.succ : ℂ) * scalarMomentum j.succ (fun x => (f x : ℂ)) x
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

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
theorem transverseDensity_present_iff_fixedPotential
    (a : Cell → ℝ) (ha : Continuous a)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ)))
    (hft : TransverseFunction f) (hpos : ∀ x, 0 < f x)
    (ρ : Cell → ℝ) (hρ : BoundedPotential ρ) (hfρ : ∀ x, ρ x = f x ^ 2)
    (k : Phase) (E : ℝ) :
    let B := stationaryField a (fun _ => C) 0
    let V := constantDensityPotential (paddedTransverseMatrix 0 C) f
    let hV := continuous_boundedPotential
      (constantDensityPotential_continuous (paddedTransverseMatrix 0 C) f hf hpos)
    PresentWithPotential (fun x i j => ρ x*B x i j) (-(E : ℂ) • potentialOperator ρ hρ) k 0 ↔
      PresentWithPotential B (potentialOperator V hV) k E := by
  dsimp only
  let B := stationaryField a (fun _ => C) 0
  let B₀ := paddedTransverseMatrix 0 C
  let V := constantDensityPotential B₀ f
  let hV := continuous_boundedPotential (constantDensityPotential_continuous B₀ f hf hpos)
  let p := scalarPhysicalFlux (fun _ => B₀) f
  let A : Field := fun x i j => ρ x*B x i j
  let Q := -(E : ℂ) • potentialOperator ρ hρ
  have hB := stationaryField_continuous a (fun _ => C) 0 ha (fun _ _ => continuous_const)
  have hSym := stationaryField_symmetric a (fun _ => C) 0 (fun _ => hCsym)
  have hp (i : Fin 3) : SmoothPeriodicScalar (p i) :=
    smooth_scalarPhysicalFlux (fun _ => B₀) f (fun _ _ => contDiff_const) hf i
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
    (fun i => (transverseDensity_stationary_flux a C f hft i).eventuallyEq) Q 0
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
      rfl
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

/-- A full transverse product chart carries every continuous axial
profile to the transformed profile and one common transverse potential.
The weak equivalence is at the same real phase and the same energy. -/
theorem exists_transverseProductDisplacement_present_iff_fixedPotential
    (η ζ : Fin 2 → TransverseCell → ℝ)
    (hη : ∀ j, ContDiff ℝ ∞ (η j ∘ transverseTorusProjection))
    (hζ : ∀ j, ContDiff ℝ ∞ (ζ j ∘ transverseTorusProjection))
    (hl : Function.LeftInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (hr : Function.RightInverse (transverseDisplacementLift ζ) (transverseDisplacementLift η))
    (G : TransverseCell → Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j, C i j = C j i)
    (hG : ∀ y i j, (∑ p, ∑ r, transverseDisplacementMatrix η y i p * G y p r *
      transverseDisplacementMatrix η y j r) = C i j) :
    ∃ (V : Cell → ℝ) (hV : BoundedPotential V), TransverseFunction V ∧
      (∀ r u, axialL2Projection r (potentialOperator V hV u) =
        potentialOperator V hV (axialL2Projection r u)) ∧
      ∀ (α : Cell → ℝ), Continuous α → ∀ (k : Phase) (E : ℝ),
        Present (stationaryField α G 0) k E ↔
          PresentWithPotential (stationaryField (transverseTransportedAxialProfile ζ α) (fun _ => C) 0)
            (potentialOperator V hV) k E := by
  let f := transverseDensityFactor ζ
  obtain ⟨hpos,hf⟩ := transverseDensityFactor_positive_smooth η ζ hη hζ hr
  let V := constantDensityPotential (paddedTransverseMatrix 0 C) f
  have hVt : TransverseFunction V := constantDensityPotential_transverse _ (transverseDensityFactor_transverse ζ)
  let hV : BoundedPotential V :=
    continuous_boundedPotential (constantDensityPotential_continuous (paddedTransverseMatrix 0 C) f hf hpos)
  refine ⟨V,hV,hVt,?_,?_⟩
  · have hInv : AxiallyInvariant (fun x _ _ => V x) :=
      axiallyInvariant_of_independent _ (fun x y h => congrArg (fun v => fun _ _ : Fin 3 => v) (hVt x y h))
    unfold potentialOperator
    intro r u
    exact (fieldEntryCLM_commutes_axial _ _ hInv 0 0 r u).symm
  · intro α hα k E
    obtain ⟨hρ,htr⟩ := transverseProductDisplacement_present_iff_profile_weighted η ζ hη hζ hl hr α G C hG
    exact (htr E k).trans (transverseDensity_present_iff_fixedPotential _
      (transverseTransportedAxialProfile_continuous ζ hζ hα) C hCsym f hf
      (transverseDensityFactor_transverse ζ) hpos _ hρ (fun x => (transverseDensityFactor_sq ζ x).symm) k E)

end PeriodicAcoustic.Class39
