import PeriodicAcoustic.Class66FullPerturbation
import PeriodicAcoustic.Class66MatchedPencil

/-! The actual post-gauge stationary pencil has the normalized signed
axial form plus the bounded potential contribution. -/

noncomputable section

open UnitAddTorus Set Filter
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic.Class66

open Class31 Class37 Class38 Class43 Class47

attribute [local instance] circleHaarMeasureSpace

theorem matchedAxialGraphOperator_pair (a θ₀ θ : ℝ) (T : CellL2 →L[ℂ] CellL2)
    (v u : formGraph 0) :
    let P := matchedNormalizedGraphMomentum a
    let V := formGraphValue 0
    inner ℂ v (matchedAxialGraphOperator a θ₀ θ T u) =
      inner ℂ (P v) (T (P u)) - ((θ₀^2 : ℝ) : ℂ)*inner ℂ (V v) (T (V u)) +
        (Complex.I*(θ : ℂ))*(inner ℂ (P v) (T (V u)) + inner ℂ (V v) (T (P u))) := by
  have hs (c : ℂ) (x y : formGraph 0) : inner ℂ x (c • y) = c*inner ℂ x y :=
    inner_smul_right x y c
  simp only [matchedAxialGraphOperator,add_apply,sub_apply,smul_apply,inner_add_right,inner_sub_right,
    ContinuousLinearMap.comp_apply,hs,ContinuousLinearMap.adjoint_inner_right]

private theorem shiftedAxialMomentum_scaled (a : ℝ) (z : ℂ) (u : formGraph 0) :
    axialShiftedMomentum (((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+z)) u =
      (((2*Real.pi : ℝ) : ℂ)) • (matchedNormalizedGraphMomentum a u + z • formGraphValue 0 u) := by
  let R : ℂ := ((2*Real.pi : ℝ) : ℂ)
  have hR : R ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  change formGraphGrad 0 0 u + (R*((a : ℂ)+z)) • formGraphValue 0 u =
    R • (((R⁻¹ • formGraphGrad 0 0 + (a : ℂ) • formGraphValue 0) u) + z • formGraphValue 0 u)
  simp only [add_apply,smul_apply,smul_add,smul_smul,mul_inv_cancel₀ hR,one_smul,mul_add,add_smul]
  abel

/-- The exact mass-cancelled stationary pencil, written with normalized
axial phase and matching heights. -/
def matchedStationaryGraphPencil (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c))
    (E a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) : formGraph 0 →L[ℂ] formGraph 0 :=
  complexFormPencil (stationaryField α G c) hA E
      (complexLinkedPhase β c (((2*Real.pi : ℝ) : ℂ)*((a : ℂ)+Complex.I*(θ : ℂ)))) +
    ((Class56.physicalScale*(θ^2-θ₀^2) : ℝ) : ℂ) • axialProfileQuadratic α hα +
      fixedGraphPotential W

theorem matchedStationaryGraphPencil_pairing
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (h0 : BoundedField (stationaryField 0 G c))
    (E a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) (v u : formGraph 0) :
    inner ℂ v (matchedStationaryGraphPencil α hα G β c hA E a θ₀ θ W u) =
      inner ℂ v (formPencil (stationaryField 0 G c) h0 E (linkedPhase β c 0) u) +
      (Class56.physicalScale : ℂ) *
        inner ℂ v (matchedAxialGraphOperator a θ₀ θ (axialProfileMultiplier α hα) u) +
      inner ℂ (formGraphValue 0 v) (W (formGraphValue 0 u)) := by
  let R : ℂ := ((2*Real.pi : ℝ) : ℂ)
  let s := R*((a : ℂ)+Complex.I*(θ : ℂ))
  have hS : complexLinkedPhase β c s = alignedShift (linkedPhase β c 0) (linkedDirection c) s := by
    funext j
    simp [complexLinkedPhase,alignedShift,smul_eq_mul]
  have hsC : conj s = R*((a : ℂ)+-(Complex.I*(θ : ℂ))) := by
    simp only [s,R,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,neg_mul]
  have h₁ (z : ℂ) (v w : formGraph 0) : inner ℂ v (z • w) = z*inner ℂ v w := inner_smul_right v w z
  have h₂ (z : ℂ) (v w : CellL2) : inner ℂ v (z • w) = z*inner ℂ v w := inner_smul_right v w z
  have h₃ (z : ℂ) (v w : CellL2) : inner ℂ (z • v) w = conj z*inner ℂ v w := inner_smul_left v w z
  change inner ℂ v ((complexFormPencil (stationaryField α G c) hA E (complexLinkedPhase β c s) +
      ((Class56.physicalScale*(θ^2-θ₀^2) : ℝ) : ℂ) • axialProfileQuadratic α hα +
        fixedGraphPotential W) u) = _
  rw [hS]
  simp only [add_apply,smul_apply,inner_add_right,h₁,axialProfileQuadratic,fixedGraphPotential,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rw [stationaryField_linkedPencil_axial_split α hα G hG β c hA h0 E s,
    matchedAxialGraphOperator_pair,hsC]
  rw [show s = R*((a : ℂ)+Complex.I*(θ : ℂ)) from rfl]
  simp only [R,shiftedAxialMomentum_scaled,map_smul,map_add,inner_add_left,inner_add_right,
    h₂,h₃,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  unfold Class56.physicalScale
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem stationaryRealReference_sign_im_zero_finite
    (a : ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (c : Fin 2 → ℝ) (h0 : BoundedField (stationaryField 0 G c)) (E : ℝ) (k : Phase)
    (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    (inner ℂ (matchedAxialGraphSign a u) (formPencil (stationaryField 0 G c) h0 E k u)).im = 0 := by
  let P := formPencil (stationaryField 0 G c) h0 E k
  change (inner ℂ (matchedAxialGraphSign a u) (P u)).im = 0
  rw [matchedAxialGraphSign_finite a J u hu]
  nth_rw 2 [← finiteAxialGraphSum J u hu]
  simp only [map_sum,inner_sum,Complex.im_sum]
  have hInner (r : ℝ) (v w : formGraph 0) :
      (inner ℂ ((r : ℂ) • v) w).im = r*(inner ℂ v w).im := by
    rw [inner_smul_left v w (r : ℂ)]
    simp [Complex.mul_im]
  apply Finset.sum_eq_zero
  intro m _
  rw [sum_inner]
  simp only [Complex.im_sum,hInner]
  apply Finset.sum_eq_zero
  intro n _
  by_cases h : n = m
  · subst m
    have hP := Inertia.formPencil_symmetric _ h0 (stationaryField_symmetric 0 G c hG) E k
    have hr : (inner ℂ (axialProjection n u) (P (axialProjection n u))).im = 0 := by
      have he := hP (axialProjection n u) (axialProjection n u)
      rw [← inner_conj_symm] at he
      have hi := congrArg Complex.im he
      simp only [Complex.conj_im] at hi
      change -(inner ℂ (axialProjection n u) (P (axialProjection n u))).im =
        (inner ℂ (axialProjection n u) (P (axialProjection n u))).im at hi
      linarith
    change Class60.axialMomentumSign a n *
      (inner ℂ (axialProjection n u) (P (axialProjection n u))).im = 0
    rw [hr,mul_zero]
  · have hZero : inner ℂ (axialProjection n u) (P (axialProjection m u)) = 0 :=
      transverseReference_pairing_eq_zero_of_disjoint_axialSupport G c h0 E k
        (by rwa [Set.disjoint_singleton]) (axialProjection_supported n u) (axialProjection_supported m u)
    simp [hZero]

theorem stationaryRealReference_sign_im_zero
    (a : ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (c : Fin 2 → ℝ) (h0 : BoundedField (stationaryField 0 G c)) (E : ℝ) (k : Phase)
    (u : formGraph 0) :
    (inner ℂ (matchedAxialGraphSign a u) (formPencil (stationaryField 0 G c) h0 E k u)).im = 0 := by
  let F (v : formGraph 0) := (inner ℂ (matchedAxialGraphSign a v)
    (formPencil (stationaryField 0 G c) h0 E k v)).im
  have hF : Continuous F := Complex.continuous_im.comp ((matchedAxialGraphSign_isometry a).continuous.inner
    (formPencil (stationaryField 0 G c) h0 E k).continuous)
  have hN (N : ℕ) : F (axialBandGraphProjection N u) = 0 := by
    apply stationaryRealReference_sign_im_zero_finite a G hG c h0 E k (Finset.Icc (-(N : ℤ)) (N : ℤ))
    intro n hn
    rw [axialBandGraphProjection_value_coeff,ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]
  exact tendsto_nhds_unique (hF.continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u))
    (tendsto_const_nhds.congr fun N => (hN N).symm)

/-- The exact physical divided signed form is the normalized axial
form at scale (4pi^2), plus the signed potential. -/
theorem matchedStationaryGraphPencil_signed_eq
    (α : Cell → ℝ) (hα : Continuous α) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ y i j, G y i j = G y j i) (β c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (h0 : BoundedField (stationaryField 0 G c))
    (E a θ₀ θ : ℝ) (W : CellL2 →L[ℂ] CellL2) (u : formGraph 0) :
    (inner ℂ (matchedAxialGraphSign a u) (matchedStationaryGraphPencil α hα G β c hA E a θ₀ θ W u)).im/θ =
      Class56.physicalScale * matchedPhysicalSignedAxialForm a θ₀ θ (axialProfileMultiplier α hα) u +
      (inner ℂ (formGraphValue 0 (matchedAxialGraphSign a u)) (W (formGraphValue 0 u))).im/θ := by
  rw [matchedStationaryGraphPencil_pairing α hα G hG β c hA h0,
    Complex.add_im,Complex.add_im,stationaryRealReference_sign_im_zero a G hG c h0 E (linkedPhase β c 0)]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,
    matchedPhysicalSignedAxialForm]
  rw [add_div,mul_div_assoc]

end PeriodicAcoustic.Class66
