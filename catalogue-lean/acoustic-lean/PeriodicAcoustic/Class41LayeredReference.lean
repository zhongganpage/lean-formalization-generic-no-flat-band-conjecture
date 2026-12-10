import PeriodicAcoustic.Class39ReferencePhysical

/-! The antiperiodic axial reference for Class 41 keeps a positive
transverse profile on the central rows and the actual coefficient on
the two exterior blocks. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The principal coefficient multiplies the square of the complex
axial momentum in an actual fixed row. -/
theorem halfShiftPencil_axialRow_pairing
    (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (V : CellL2 →L[ℂ] CellL2) (E τ : ℝ)
    (r : ℤ) (v u : formGraph 0) (hv : axialProjection r v = v) (hu : axialProjection r u = u) :
    let T := complexPencilWithPotential (stationaryField α G 0) hA E V (halfShiftPhase b τ)
    let H := formPencil (stationaryField 0 G 0) hB E (linkedPhase b 0 0)
    let z := (axialLabelMomentum r : ℂ)+(Real.pi : ℂ)+(τ : ℂ)*Complex.I
    inner ℂ v (T u) = inner ℂ v (H u) +
      z^2 * inner ℂ (formGraphValue 0 v) (axialProfileMultiplier α hα (formGraphValue 0 u)) +
      inner ℂ (formGraphValue 0 v) (V (formGraphValue 0 u)) := by
  dsimp only [halfShiftPhase]
  rw [inner_complexPencilWithPotential,stationaryField_linkedPencil_axial_split α hα G hG b 0 hA hB]
  have hgrad {w : formGraph 0} (hw : axialProjection r w = w) :
      formGraphGrad 0 0 w = (axialLabelMomentum r : ℂ) • formGraphValue 0 w := by
    have h := axialProjection_first_grad 0 r w
    rw [hw] at h
    simpa only [axialLabelMomentum,Pi.zero_apply,add_zero] using h
  simp only [axialShiftedMomentum,hgrad hv,hgrad hu,← add_smul,map_smul,inner_smul_left,inner_smul_right,
    map_add,Complex.conj_ofReal,Complex.conj_conj,pow_two]
  ring

private theorem halfShiftSign_mul_row_ge (r : ℤ) : 1 ≤ halfShiftSign r*(2*(r:ℝ)+1) := by
  unfold halfShiftSign
  by_cases h : 0 ≤ r
  · rw [ite_eq_left h,one_mul]
    have hr : 0 ≤ (r:ℝ) := by exact_mod_cast h
    linarith only [hr]
  · rw [ite_eq_right h,neg_one_mul]
    have hr : (r:ℝ) ≤ -1 := by exact_mod_cast (show r ≤ (-1:ℤ) by omega)
    linarith only [hr]

/-- On a central axial row the pointwise floor of the coefficient gives
the signed lower bound, including at the axial label zero. -/
theorem halfShiftPencil_signed_row_of_profile
    (α : Cell → ℝ) (hα : Continuous α) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hFloor : ∀ x, a₀ ≤ α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (V : CellL2 →L[ℂ] CellL2) (hV : IsSelfAdjoint V) (r : ℤ) (u : formGraph 0)
    (hu : axialProjection r u = u) :
    τ*(2*Real.pi*a₀)*‖formGraphValue 0 u‖^2 ≤ halfShiftSign r *
      (inner ℂ u (complexPencilWithPotential (stationaryField α G 0) hA E V
        (halfShiftPhase b τ) u)).im := by
  rw [halfShiftPencil_im_diagonal α hα G hG b hA hB E τ V hV u,
    axialAnticommutatorValue_of_axialProjection_self α hα r u hu]
  let f := formGraphValue 0 u
  let x := (inner ℂ f (axialProfileMultiplier α hα f)).re
  have hfloor : a₀*‖f‖^2 ≤ x := axialProfileMultiplier_floor_of_pointwise hα hFloor f
  have hx : 0 ≤ x := (mul_nonneg ha₀.le (sq_nonneg _)).trans hfloor
  change τ*(2*Real.pi*a₀)*‖f‖^2 ≤ halfShiftSign r*(τ*((4*Real.pi*(r:ℝ))*x+2*Real.pi*x))
  calc
    _ = (τ*(2*Real.pi))*(a₀*‖f‖^2) := by ring
    _ ≤ (τ*(2*Real.pi))*x := mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ ≤ (τ*(2*Real.pi))*(halfShiftSign r*(2*(r:ℝ)+1)*x) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (halfShiftSign_mul_row_ge r) hx) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- The layered central profile can vary transversely while keeping the
same ordinary-mass inverse bound as its constant lower bound. The
reference inverse and its adjoint also satisfy the exact row equations. -/
theorem exists_layeredHalfShiftReferenceInverse
    (α αref : Cell → ℝ) (hα : Continuous α) (hαref : Continuous αref)
    {a A a₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hFloor : ∀ x, a ≤ α x) (hCap : ∀ x, |α x| ≤ A) (hFloorRef : ∀ x, a₀ ≤ αref x)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j:ℝ)|^2*e j))
    (hLag : ∀ r m {v u : CellL2}, AxialL2SupportedOn {r} v → AxialL2SupportedOn {m} u →
      ‖inner ℂ v (axialProfileMultiplier α hα u)‖ ≤ e (r-m)*‖v‖*‖u‖)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (b : TransversePhase) (hA : BoundedField (stationaryField α G 0))
    (hAref : BoundedField (stationaryField αref G 0))
    (hB : BoundedField (stationaryField 0 G 0)) (E : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (W V : CellL2 →L[ℂ] CellL2) (hW : IsSelfAdjoint W) (hV : IsSelfAdjoint V) {N : ℕ}
    (hN : axialSameSignError N e ≤ a) (hRadius : a₀ ≤ a*((N:ℝ)+1)-A) :
    let Tout := complexPencilWithPotential (stationaryField α G 0) hA E (W+V) (halfShiftPhase b τ)
    let Tin := complexPencilWithPotential (stationaryField αref G 0) hAref E V (halfShiftPhase b τ)
    let Uout := complexPencilWithPotential (stationaryField α G 0) hA E (W+V) (halfShiftPhase b (-τ))
    let Uin := complexPencilWithPotential (stationaryField αref G 0) hAref E V (halfShiftPhase b (-τ))
    let ρ := (τ*(2*Real.pi*a₀))⁻¹
    ∃ Y Y' : CellL2 →L[ℂ] formGraph 0,
      let R := (formGraphValue 0).comp Y
      let R' := (formGraphValue 0).comp Y'
      IsHalfShiftReferenceInverse N Tout Tin Y ∧ IsHalfShiftReferenceInverse N Uout Uin Y' ∧
      ‖R‖ ≤ ρ ∧ R.adjoint = R' ∧
      HasHalfShiftReferenceRows N Tout Tin R ρ ∧ HasHalfShiftReferenceRows N Uout Uin R' ρ := by
  dsimp only
  let Aout := stationaryField α G 0
  let Ain := stationaryField αref G 0
  let z := halfShiftPhase b τ
  let z' := halfShiftPhase b (-τ)
  let Tout := complexPencilWithPotential Aout hA E (W+V) z
  let Tin := complexPencilWithPotential Ain hAref E V z
  let Uout := complexPencilWithPotential Aout hA E (W+V) z'
  let Uin := complexPencilWithPotential Ain hAref E V z'
  let γ := τ*(2*Real.pi*a₀)
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  have hCo := stationaryField_continuous α G 0 hα hG
  have hCi := stationaryField_continuous αref G 0 hαref hG
  have hSo := stationaryField_symmetric α G 0 hGsym
  have hSi := stationaryField_symmetric αref G 0 hGsym
  obtain ⟨ao,hao,ho⟩ := (positiveField_iff_uniform hCo).mp
    (stationaryField_positive α G 0 (fun x => ha.trans_le (hFloor x)) hGpos)
  obtain ⟨ai,hai,hi⟩ := (positiveField_iff_uniform hCi).mp
    (stationaryField_positive αref G 0 (fun x => ha₀.trans_le (hFloorRef x)) hGpos)
  let T (r : HalfShiftReferenceBlock N) := halfShiftReferenceBlockPencil N Tout Tin r
  let U (r : HalfShiftReferenceBlock N) := halfShiftReferenceBlockPencil N Uout Uin r
  have hAdj (r : HalfShiftReferenceBlock N) (v u : formGraph 0) :
      inner ℂ v (T r u) = star (inner ℂ u (U r v)) := by
    have hz : (fun i => conj (z i)) = z' := halfShiftPhase_conj b τ
    simp only [T,U,halfShiftReferenceBlockPencil]
    split_ifs
    · simpa only [Tin,Uin,hz] using complexPencilWithPotential_conjugate_pairing Ain hAref hSi V hV E z v u
    · simpa only [Tout,Uout,hz] using
        complexPencilWithPotential_conjugate_pairing Aout hA hSo (W+V) (hW.add hV) E z v u
  have hReT (r : HalfShiftReferenceBlock N) :
      ∃ d > 0, ∃ B ≥ 0, ∀ u : formGraph 0,
        d*‖u‖^2 ≤ (inner ℂ u (T r u)).re+B*‖formGraphValue 0 u‖^2 := by
    dsimp only [T,halfShiftReferenceBlockPencil]
    split_ifs
    · exact physicalGarding_withPotential Ain hAref hCi hSi hai hi V E z
    · exact physicalGarding_withPotential Aout hA hCo hSo hao ho (W+V) E z
  have hReU (r : HalfShiftReferenceBlock N) :
      ∃ d > 0, ∃ B ≥ 0, ∀ u : formGraph 0,
        d*‖u‖^2 ≤ (inner ℂ u (U r u)).re+B*‖formGraphValue 0 u‖^2 := by
    dsimp only [U,halfShiftReferenceBlockPencil]
    split_ifs
    · exact physicalGarding_withPotential Ain hAref hCi hSi hai hi V E z'
    · exact physicalGarding_withPotential Aout hA hCo hSo hao ho (W+V) E z'
  have hImT (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ halfShiftSign r*(inner ℂ u.1 (T r u.1)).im := by
    dsimp only [T,halfShiftReferenceBlockPencil]
    by_cases hr : |(r:ℤ)| ≤ (N:ℤ)
    · rw [ite_eq_left hr,finiteBlockValue_apply]
      have hu : axialProjection (r:ℤ) u.1 = u.1 :=
        (finiteReferenceGraphProjection_central (abs_le.mp hr) u.1).symm.trans
          (finiteBlockGraph_projection_self N r u)
      exact halfShiftPencil_signed_row_of_profile αref hαref ha₀ hFloorRef G hGsym b
        hAref hB E hτ.le V hV r u.1 hu
    · rw [ite_eq_right hr]
      have hConst := continuous_boundedField (stationaryField_continuous (fun _ => a₀) G 0 continuous_const hG)
      simpa only [halfShiftReferenceBlockPencil,ite_eq_right hr] using
        halfShiftReferenceBlock_signedGap α hα ha ha₀ hFloor hCap e he hMoment hLag G hGsym b hA hConst hB
          E hτ.le W V hW hV hN hRadius r u
  have hImU (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r) :
      γ*‖finiteBlockValue N r u‖^2 ≤ (-halfShiftSign r)*(inner ℂ u.1 (U r u.1)).im := by
    have h := congrArg Complex.im (hAdj r u.1 u.1)
    change (inner ℂ u.1 (T r u.1)).im = (conj (inner ℂ u.1 (U r u.1))).im at h
    rw [Complex.conj_im] at h
    rw [neg_mul,← mul_neg,← h]
    exact hImT r u
  have hTsolve (r : HalfShiftReferenceBlock N) :=
    (fun ⟨d,hd,B,hB',h⟩ =>
      exists_finiteBlockWeakInverse_signed N r (T r) hd hB' hγ (abs_halfShiftSign r) h (hImT r)) (hReT r)
  have hUsolve (r : HalfShiftReferenceBlock N) :=
    (fun ⟨d,hd,B,hB',h⟩ =>
      exists_finiteBlockWeakInverse_signed N r (U r) hd hB' hγ
        (by rw [abs_neg,abs_halfShiftSign]) h (hImU r)) (hReU r)
  choose S hS hNormS hUniqueS using hTsolve
  choose Q hQ hNormQ hUniqueQ using hUsolve
  exact ⟨halfShiftGraphSum S,halfShiftGraphSum Q,
    halfShiftGraphSum_inverse Tout Tin S hS hUniqueS,
    halfShiftGraphSum_inverse Uout Uin Q hQ hUniqueQ,
    halfShiftValueSum_norm_le Tout Tin S hS hγ (fun r => halfShiftSign r)
      (fun r => abs_halfShiftSign r) hImT,
    halfShiftValueSum_adjoint Tout Tin Uout Uin hAdj S Q hS hQ,
    halfShiftValueSum_hasRows Tout Tin S hS hNormS,
    halfShiftValueSum_hasRows Uout Uin Q hQ hNormQ⟩

end PeriodicAcoustic.Class41
