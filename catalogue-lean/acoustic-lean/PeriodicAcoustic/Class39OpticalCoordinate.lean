import PeriodicAcoustic.Class39OpticalAxialDensity
import PeriodicAcoustic.WeightedAxialOptical
import PeriodicAcoustic.Class37PaddedTransversePotential

/-! The fixed axial optical coordinate for Class 39 acts on every smooth
profile and preserves the real Bloch phase and physical energy. -/

noncomputable section

set_option maxHeartbeats 1500000

open Function MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The optical half-density uses the inverse Jacobian. -/
def axialOpticalHalfDensity (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ) (x : Cell) : ℝ :=
  Real.sqrt ((J (displacementMap ψ x))⁻¹)

/-- The transformed axial coefficient is the old coefficient times the
square of the forward Jacobian, both evaluated in the old coordinate. -/
def axialOpticalTransportedProfile (ψ : Fin 3 → Cell → ℝ) (J α : Cell → ℝ) (x : Cell) : ℝ :=
  (J (displacementMap ψ x))^2*α (displacementMap ψ x)

theorem axialOpticalTransportedProfile_lift
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (hJ : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (α : Cell → ℝ) (x : Phase) :
    axialOpticalTransportedProfile D.ψ J α (torusProjection x) =
      (j (C.map.symm (x 0)))^2*α (torusProjection (axialCoordinateLift C.map.symm x)) := by
  unfold axialOpticalTransportedProfile
  rw [← displacementLift_descends,D.inverse_lift,hJ]
  simp [axialCoordinateLift]

private theorem smooth_comp_axial_displacement
    (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ)
    (u : Cell → ℝ) (hu : ContDiff ℝ ∞ (u ∘ torusProjection)) :
    ContDiff ℝ ∞ (fun y : Phase => u (displacementMap ψ (torusProjection y))) := by
  simp_rw [← displacementLift_descends]
  exact hu.comp hψ.lift

private theorem smoothPeriodic_real_lift {u : Cell → ℝ}
    (hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) :
    ContDiff ℝ ∞ (u ∘ torusProjection) := by
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
    Complex.reCLM.contDiff.comp hu

theorem axialOpticalTransportedProfile_smooth
    (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ) (J α : Cell → ℝ)
    (hJ : ContDiff ℝ ∞ (J ∘ torusProjection))
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) :
    SmoothPeriodicScalar (fun x => (axialOpticalTransportedProfile ψ J α x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (((smooth_comp_axial_displacement ψ hψ J hJ).pow 2).mul
    (smooth_comp_axial_displacement ψ hψ α (smoothPeriodic_real_lift hα)))

theorem axialOpticalHalfDensity_smooth
    (ψ : Fin 3 → Cell → ℝ) (hψ : SmoothDisplacement ψ) (J : Cell → ℝ)
    (hJ : ContDiff ℝ ∞ (J ∘ torusProjection)) (hJpos : ∀ x, 0 < J x) :
    SmoothPeriodicScalar (fun x => (axialOpticalHalfDensity ψ J x : ℂ)) := by
  have h1 := (smooth_comp_axial_displacement ψ hψ J hJ).inv
    (fun x => (hJpos (displacementMap ψ (torusProjection x))).ne')
  exact Complex.ofRealCLM.contDiff.comp
    (h1.sqrt fun x => (inv_pos.mpr (hJpos (displacementMap ψ (torusProjection x)))).ne')

theorem axialOpticalHalfDensity_pos (ψ : Fin 3 → Cell → ℝ) (J : Cell → ℝ)
    (hJ : ∀ x, 0 < J x) (x : Cell) :
    0 < axialOpticalHalfDensity ψ J x :=
  Real.sqrt_pos.mpr (inv_pos.mpr (hJ _))

private theorem axialProfile_dependsOnlyOnAxial (g : ℝ → ℝ) (hg : Function.Periodic g 1) :
    DependsOnlyOnAxial (axialProfile g) := by
  intro x y h
  obtain ⟨X,rfl⟩ := torusProjection_quotient.surjective x
  obtain ⟨Y,rfl⟩ := torusProjection_quotient.surjective y
  let Z := Function.update Y 0 (X 0)
  have hZ : torusProjection Z = torusProjection Y := by
    funext i
    by_cases hi : i = 0
    · subst i
      simpa only [Z,torusProjection,Function.update_self] using h
    · simp only [Z,torusProjection,Function.update_of_ne hi]
  rw [← hZ,axialProfile_lift g hg,axialProfile_lift g hg]
  simp [Z]

theorem axialOpticalHalfDensity_axial
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJlift : ∀ y : Phase, J (torusProjection y) = j (y 0)) (hjper : Function.Periodic j 1) :
    DependsOnlyOnAxial (axialOpticalHalfDensity D.ψ J) := by
  let f₀ (x : ℝ) := Real.sqrt ((j (C.map.symm x))⁻¹)
  have hf₀ : Function.Periodic f₀ 1 := by
    intro x
    dsimp only [f₀]
    have he := C.inverse_add_int x 1
    rw [Int.cast_one] at he
    rw [he,hjper]
  have he : axialOpticalHalfDensity D.ψ J = axialProfile f₀ := by
    funext x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [axialProfile_lift f₀ hf₀,axialOpticalHalfDensity,← displacementLift_descends,D.inverse_lift,hJlift]
    simp [f₀,axialCoordinateLift]
  rw [he]
  exact axialProfile_dependsOnlyOnAxial f₀ hf₀

theorem axialOpticalHalfDensity_sq_eq_inverse_jacobian
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (hJpos : ∀ x, 0 < J x) (x : Cell) :
    (axialOpticalHalfDensity D.ψ J x)^2 = displacementJacobian D.ψ x := by
  have hh := inverse_displacement_jacobian D.smooth_inverse D.smooth_forward D.right x
  rw [D.jacobian] at hh
  rw [axialOpticalHalfDensity,Real.sq_sqrt (inv_nonneg.mpr (hJpos _).le)]
  exact (eq_inv_of_mul_eq_one_left hh).symm

private theorem axialOpticalMap_left
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (x : Cell) :
    displacementMap D.ψ (displacementMap D.χ x) = x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,D.left]

/-- The axial product chart leaves the transverse block unchanged,
including when it is a variable coefficient in the transverse variables. -/
theorem axialOptical_stationary_present_iff_weighted
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let ρ := displacementJacobian D.ψ
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      Present (stationaryField α G 0) k E ↔
        PresentWithPotential (fun x i j => ρ x*stationaryField a G 0 x i j)
          (-(E : ℂ) • potentialOperator ρ hρ) k 0 := by
  let a := axialOpticalTransportedProfile D.ψ J α
  let ρ := displacementJacobian D.ψ
  let A := stationaryField α G 0
  let B := stationaryField a G 0
  apply smooth_displacement_present_iff_weighted D.χ D.ψ D.smooth_forward D.smooth_inverse D.left D.right A
    (fun x i j => ρ x*B x i j)
  intro x i j
  let d (i : Fin 3) := if i = 0 then J x else 1
  have hmat (i p : Fin 3) : displacementMatrix D.χ x i p = if i = p then d i else 0 := D.matrix x i p
  have hsum : (∑ p, ∑ r, displacementMatrix D.χ x i p*A x p r*displacementMatrix D.χ x j r) =
      d i*A x i j*d j := by
    simp only [hmat,ite_mul,mul_ite,zero_mul,mul_zero]
    simp
  rw [hsum,← mul_assoc,inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left,one_mul]
  let X := displacementMap D.χ x
  have hX : transversePoint X = transversePoint x := by
    funext l
    exact D.transverse x l.succ (Fin.succ_ne_zero l)
  have haX : a X = (J x)^2*α x := by
    change (J (displacementMap D.ψ (displacementMap D.χ x)))^2*
      α (displacementMap D.ψ (displacementMap D.χ x)) = _
    rw [axialOpticalMap_left D x]
  change paddedTransverseMatrix (a X) (G (transversePoint X)) i j =
    d i*paddedTransverseMatrix (α x) (G (transversePoint x)) i j*d j
  rw [hX,haX]
  let M : Matrix (Fin 2) (Fin 2) ℝ := G (transversePoint x)
  change paddedTransverseMatrix ((J x)^2*α x) M i j = d i*paddedTransverseMatrix (α x) M i j*d j
  clear hsum
  revert j
  refine Fin.cases (fun j => ?_) (fun i j => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_zero_zero,paddedTransverseMatrix_zero_zero]
      simp only [d,ite_true]
      ring
    · rw [paddedTransverseMatrix_zero_succ,paddedTransverseMatrix_zero_succ]
      simp
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [paddedTransverseMatrix_succ_zero,paddedTransverseMatrix_succ_zero]
      simp
    · rw [paddedTransverseMatrix_succ_succ,paddedTransverseMatrix_succ_succ]
      simp [d,Fin.succ_ne_zero]

/-- With the original axial profile fixed to the optical reference, the
new axial coefficient is a positive constant. -/
theorem axialOpticalTransportedProfile_reference
    (a₀ : ℝ → ℝ) (hper : Function.Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (ψ : Fin 3 → Cell → ℝ) :
    axialOpticalTransportedProfile ψ (axialProfile (opticalJacobian a₀ (fun _ => 1))) (axialProfile a₀) =
      fun _ => (1/opticalLength a₀ (fun _ => 1)^2 : ℝ) := by
  funext x
  have hh := axialProfile_optical_balance a₀ (fun _ => 1) hper
    (fun _ => rfl) hpos (fun _ => zero_lt_one) (displacementMap ψ x)
  simpa only [axialOpticalTransportedProfile,mul_comm,axialProfile,mul_one,one_mul] using hh

/-- The exact real weak fibre after fixing the axial optical chart.
The transported axial coefficient and its scalar product-rule correction
are the only changes in the differential expression. -/
theorem axialOptical_stationary_present_iff_fixedPotential
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J)
    (hJlift : ∀ y : Phase, J (torusProjection y) = j (y 0))
    (hjper : Function.Periodic j 1) (hJsmooth : ContDiff ℝ ∞ (J ∘ torusProjection))
    (hJpos : ∀ x, 0 < J x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let f := axialOpticalHalfDensity D.ψ J
    let V := axialDensityCorrection a f
    ∃ hV : BoundedPotential V, ∀ (k : Phase) (E : ℝ),
      Present (stationaryField α G 0) k E ↔
        PresentWithPotential (stationaryField a G 0) (potentialOperator V hV) k E := by
  dsimp only
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := axialOpticalHalfDensity D.ψ J
  let V := axialDensityCorrection a f
  let B := stationaryField a G 0
  have ha := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJsmooth hα
  have hf := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJsmooth hJpos
  have hpos := axialOpticalHalfDensity_pos D.ψ J hJpos
  have hax := axialOpticalHalfDensity_axial D hJlift hjper
  let hV : BoundedPotential V := continuous_boundedPotential
    (Complex.continuous_re.comp (axialDensityCorrection_smooth a f ha hf hpos).continuous)
  have hb (i j : Fin 3) : Continuous (fun x => B x i j) :=
    stationaryField_continuous a G 0 (Complex.continuous_re.comp ha.continuous) hG i j
  have hsym := stationaryField_symmetric a G 0 hGsym
  have hcol (x : Cell) (i : Fin 3) : B x i 0 = if i = 0 then a x else 0 := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := G (transversePoint x)
    change paddedTransverseMatrix (a x) M i 0 = _
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [paddedTransverseMatrix_zero_zero]
      simp
    · rw [paddedTransverseMatrix_succ_zero,ite_eq_right (Fin.succ_ne_zero i)]
  obtain ⟨hρ,htransport⟩ := axialOptical_stationary_present_iff_weighted D α G
  refine ⟨hV,fun k E => (htransport E k).trans ?_⟩
  exact axialDensity_present_iff_fixedPotential B hb hsym a f ha hf hax hpos hcol
    (displacementJacobian D.ψ) hρ (fun x => (axialOpticalHalfDensity_sq_eq_inverse_jacobian D hJpos x).symm) k E

/-- The displacement fixed by one reference axial profile. It is
independent of the varying coefficients and the energy. -/
def fixedAxialOpticalDisplacement (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀)
    (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t) :
    AxialOpticalDisplacement
      (axialOpticalChart a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one) hper (fun _ => rfl))
      (axialProfile (opticalJacobian a₀ (fun _ => 1))) :=
  (axialOpticalChart a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one) hper (fun _ => rfl)).displacements _
    (axialProfile_lift _ (opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)))
    (opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one))

/-- The exact Class 39 fixed-chart normalization for any smooth
axial coefficient and any continuous symmetric transverse block. -/
theorem fixedAxialOptical_present_iff
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let a := axialOpticalTransportedProfile D.ψ J α
    let f := axialOpticalHalfDensity D.ψ J
    let V := axialDensityCorrection a f
    ∃ hV : BoundedPotential V, ∀ (k : Phase) (E : ℝ),
      Present (stationaryField α G 0) k E ↔
        PresentWithPotential (stationaryField a G 0) (potentialOperator V hV) k E := by
  let j := opticalJacobian a₀ (fun _ => 1)
  have hJper : Periodic j 1 := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hJpos : ∀ t, 0 < j t :=
    opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJsm : ContDiff ℝ ∞ j :=
    opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  exact axialOptical_stationary_present_iff_fixedPotential (fixedAxialOpticalDisplacement a₀ ha₀ hper hpos)
    (axialProfile_lift j hJper) hJper (axialProfile_smooth j hJper hJsm) (axialProfile_positive j hJpos)
    α hα G hG hGsym

/-- The perturbation from the fixed optical reference is precisely the
transport of the original difference, and the reference value is constant. -/
theorem fixedAxialOptical_profile_split
    (a₀ : ℝ → ℝ) (hper : Periodic a₀ 1) (hpos : ∀ t, 0 < a₀ t)
    (ψ : Fin 3 → Cell → ℝ) (α : Cell → ℝ) (x : Cell) :
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
    axialOpticalTransportedProfile ψ J α x =
      κ+axialOpticalTransportedProfile ψ J (α-axialProfile a₀) x := by
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  have h := congrFun (axialOpticalTransportedProfile_reference a₀ hper hpos ψ) x
  change axialOpticalTransportedProfile ψ J (axialProfile a₀) x = κ at h
  change axialOpticalTransportedProfile ψ J α x =
    κ+axialOpticalTransportedProfile ψ J (α-axialProfile a₀) x
  rw [← h]
  simp only [axialOpticalTransportedProfile,Pi.sub_apply]
  ring

end PeriodicAcoustic.Class39

