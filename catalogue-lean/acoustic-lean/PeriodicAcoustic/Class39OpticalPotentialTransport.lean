import PeriodicAcoustic.Class39OpticalCoordinate
import PeriodicAcoustic.TransverseShear

/-! A bounded scalar potential follows a torus chart and acquires the same
inverse-Jacobian factor as the mass. In an axial chart a transverse potential
is unchanged as a function. -/

noncomputable section

open MeasureTheory Filter Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The weighted potential pairing under a coordinate change. -/
theorem ConductivityChange.potential_pullback {F : Cell → Cell} {D A C : Field}
    {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    {k q : Phase} (P : FibreCoordinatePullback F D k q)
    (hr : BoundedPotential density) (V W : Cell → ℝ) (hV : BoundedPotential V)
    (hW : BoundedPotential W) (hVW : ∀ᵐ x ∂(volume : Measure Cell), V x = W (F x))
    (v u : formGraph q) :
    inner ℂ (formGraphValue k (P.map v)) (potentialOperator V hV (formGraphValue k (P.map u))) =
      inner ℂ (formGraphValue q v)
        ((potentialOperator density hr).comp (potentialOperator W hW) (formGraphValue q u)) := by
  rw [ContinuousLinearMap.comp_apply, inner_potentialOperator V, inner_potentialOperator density]
  have he :
      (∫ y, inner ℂ (formGraphValue q v y)
        ((density y : ℂ) * potentialOperator W hW (formGraphValue q u) y)) =
      ∫ y, inner ℂ (formGraphValue q v y)
        ((density y : ℂ) * ((W y : ℂ) * formGraphValue q u y)) := by
    apply integral_congr_ae
    filter_upwards [potentialOperator_ae W hW (formGraphValue q u)] with y hy
    rw [hy]
  rw [he, h.integrate (fun y => inner ℂ (formGraphValue q v y)
    ((density y : ℂ) * ((W y : ℂ) * formGraphValue q u y)))]
  apply integral_congr_ae
  filter_upwards [P.value_ae v, P.value_ae u, P.phase_unit, h.inverseJacobian, hVW] with x hv hu hη hj hVW
  have hc : (jac x : ℂ) * (density (F x) : ℂ) = 1 := by exact_mod_cast hj
  rw [hv, hu, hVW]
  simp only [RCLike.inner_apply, map_mul]
  calc
    _ = (conj (P.phase x) * P.phase x) *
        ((W (F x) : ℂ) * (formGraphValue q u (F x)) * conj (formGraphValue q v (F x))) := by ring
    _ = _ := by
      rw [hη, one_mul]
      linear_combination -((W (F x) : ℂ) * formGraphValue q u (F x) *
        conj (formGraphValue q v (F x))) * hc

/-- Exact real weak-fibre transport for a bounded potential. -/
theorem ConductivityChange.potential_present_iff_weighted {F : Cell → Cell} {D A C : Field}
    {jac density : Cell → ℝ} (h : ConductivityChange F D A C jac density)
    {k q : Phase} (P : FibreCoordinatePullback F D k q)
    (hr : BoundedPotential density) (V W : Cell → ℝ) (hV : BoundedPotential V)
    (hW : BoundedPotential W) (hVW : ∀ᵐ x ∂(volume : Measure Cell), V x = W (F x)) (E : ℝ) :
    PresentWithPotential A (potentialOperator V hV) k E ↔
      PresentWithPotential C
        ((potentialOperator density hr).comp (potentialOperator W hW - (E : ℂ) • 1)) q 0 := by
  apply potential_present_congr A C k q E _ _ P.map.symm.toContinuousLinearMap P.map.symm.bijective
  intro v u
  let v' := P.map.symm v
  let u' := P.map.symm u
  have hw := h.weakForm_pullback P v' u'
  have hmass := h.mass_pullback P hr v' u'
  have hpot := h.potential_pullback P hr V W hV hW hVW v' u'
  simp only [v', u', P.map.apply_symm_apply] at hw hmass hpot
  change weakForm C (formGraphEquiv q (P.map.symm v)) (formGraphEquiv q (P.map.symm u)) +
    inner ℂ (formGraphValue q (P.map.symm v))
      ((potentialOperator density hr).comp (potentialOperator W hW - (E : ℂ) • 1)
        (formGraphValue q (P.map.symm u))) = _
  rw [← hw, hmass, hpot]
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, one_apply_eq_self, map_sub,
    map_smul, inner_sub_right, inner_smul_right]
  ring

private theorem potential_inverse_displacement_map {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    Function.LeftInverse (displacementMap ψ) (displacementMap χ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends, ← displacementLift_descends, hl]

private theorem potential_inverse_displacement_shift {χ ψ : Fin 3 → Cell → ℝ}
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) (i : Fin 3) :
    ψ i (displacementMap χ x) = -χ i x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have h := congrFun (hl y) i
  change y i + χ i (torusProjection y) + ψ i (torusProjection (displacementLift χ y)) = y i at h
  linarith

local instance class39PotentialChartProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem potential_bounded_displacement_map {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ)) :
    BoundedChartMap (displacementMap χ) := by
  have hpos (x : Cell) : 0 < displacementJacobian χ x := by
    apply lt_of_le_of_ne (abs_nonneg _)
    intro hz
    change 0 = displacementJacobian χ x at hz
    have he := inverse_displacement_jacobian hχ hψ hl x
    rw [← hz,zero_mul] at he
    exact zero_ne_one he
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hχ.jacobian_continuous.continuousOn
  exact BoundedChartMap.of_integral_substitution _ hχ.map_continuous.measurable _
    (hχ.jacobian_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ (hpos x) (Eventually.of_forall fun y => hx (mem_univ y))
    (hχ.integral_substitution ⟨hl.injective,hr.surjective⟩)

/-- A smooth marked torus chart carries the transported potential and energy
with the common inverse-Jacobian weight. -/
theorem smooth_displacement_potential_present_iff_weighted (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ))
    (hr : Function.RightInverse (displacementLift ψ) (displacementLift χ)) (A C : Field)
    (htransform : ∀ x i j, displacementJacobian χ x * C (displacementMap χ x) i j =
      ∑ p, ∑ r, displacementMatrix χ x i p * A x p r * displacementMatrix χ x j r)
    (V W : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential W)
    (hVW : ∀ᵐ x ∂(volume : Measure Cell), V x = W (displacementMap χ x)) :
    ∃ hρ : BoundedPotential (displacementJacobian ψ), ∀ E k,
      PresentWithPotential A (potentialOperator V hV) k E ↔ PresentWithPotential C
        ((potentialOperator (displacementJacobian ψ) hρ).comp (potentialOperator W hW - (E : ℂ) • 1))
        k 0 := by
  have hc : ConductivityChange (displacementMap χ) (displacementMatrix χ) A C
      (displacementJacobian χ) (displacementJacobian ψ) :=
    ⟨hχ.integral_substitution ⟨hl.injective,hr.surjective⟩,
      Eventually.of_forall (inverse_displacement_jacobian hχ hψ hl),Eventually.of_forall htransform⟩
  let hρ := continuous_boundedPotential hψ.jacobian_continuous
  refine ⟨hρ, fun E k => ?_⟩
  obtain ⟨P⟩ := exists_fibreCoordinatePullback_of_bounded_displacements k χ ψ hχ.complex_coord hψ.complex_coord
    (displacementMatrix χ) (displacementMatrix ψ) (continuous_boundedField hχ.matrix_continuous)
    (continuous_boundedField hψ.matrix_continuous) hχ.matrix_complex hψ.matrix_complex
    (potential_bounded_displacement_map hχ hψ hl hr) (potential_bounded_displacement_map hψ hχ hr hl)
    (potential_inverse_displacement_map hl) (potential_inverse_displacement_map hr)
    (potential_inverse_displacement_shift hl)
  exact hc.potential_present_iff_weighted P hρ V W hV hW hVW E

end PeriodicAcoustic


namespace PeriodicAcoustic.Class39

open Class35 Class37 Class43

set_option maxHeartbeats 1000000

private theorem potential_axialOpticalMap_left
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (x : Cell) :
    displacementMap D.ψ (displacementMap D.χ x) = x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,D.left]

/-- The axial product chart leaves the transverse block unchanged,
including when it is a variable coefficient in the transverse variables. -/
theorem axialOptical_stationary_potential_present_iff_weighted
    {j : ℝ → ℝ} {C : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement C J) (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (V : Cell → ℝ) (hV : BoundedPotential V) (htrans : TransverseFunction V) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let ρ := displacementJacobian D.ψ
    ∃ hρ : BoundedPotential ρ, ∀ (E : ℝ) (k : Phase),
      PresentWithPotential (stationaryField α G 0) (potentialOperator V hV) k E ↔
        PresentWithPotential (fun x i j => ρ x*stationaryField a G 0 x i j)
          ((potentialOperator ρ hρ).comp (potentialOperator V hV - (E : ℂ) • 1)) k 0 := by
  let a := axialOpticalTransportedProfile D.ψ J α
  let ρ := displacementJacobian D.ψ
  let A := stationaryField α G 0
  let B := stationaryField a G 0
  refine smooth_displacement_potential_present_iff_weighted D.χ D.ψ D.smooth_forward D.smooth_inverse D.left D.right A
    (fun x i j => ρ x*B x i j) ?_ V V hV hV (Eventually.of_forall fun x =>
      htrans x _ (fun i hi => (D.transverse x i hi).symm))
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
    rw [potential_axialOpticalMap_left D x]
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

end PeriodicAcoustic.Class39

