import PeriodicAcoustic.Class41EnergyWeakOptical

/-! The energy-dependent coordinate transformation at the level of
the full graph pairings. A single graph map serves the whole shell. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class39 Class41

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalMap_left {χ ψ : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) :
    Function.LeftInverse (displacementMap ψ) (displacementMap χ) := by
  intro x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends,← displacementLift_descends,h]

private theorem opticalMap_shift {χ ψ : Fin 3 → Cell → ℝ}
    (h : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) (i : Fin 3) :
    ψ i (displacementMap χ x) = -χ i x := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  rw [← displacementLift_descends]
  have he := congrFun (h y) i
  change y i + χ i (torusProjection y) + ψ i (torusProjection (displacementLift χ y)) = y i at he
  linarith

private theorem opticalMap_bounded {χ ψ : Fin 3 → Cell → ℝ}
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

/-- A graph pullback preserves the vanishing of a passive gradient
when the corresponding chart column is the identity column. -/
theorem graphPullback_passiveGrad_eq_zero_iff
    {F G : Cell → Cell} {D : Field} {k q : Phase} (P : FibreCoordinatePullback F D k q)
    (hF : Measure.QuasiMeasurePreserving F (volume : Measure Cell) volume)
    (hG : Measure.QuasiMeasurePreserving G (volume : Measure Cell) volume)
    (hFG : Function.RightInverse G F) (j : Fin 3)
    (hD : ∀ᵐ x ∂(volume : Measure Cell), ∀ i, D x i j = if i = j then 1 else 0)
    (u : formGraph q) :
    formGraphGrad k j (P.map u) = 0 ↔ formGraphGrad q j u = 0 := by
  let V := formGraphGrad q j u
  let W := formGraphGrad k j (P.map u)
  have hg : ∀ᵐ x ∂(volume : Measure Cell), W x = P.phase x * V (F x) := by
    filter_upwards [P.grad_ae u j,hD] with x hx hd
    change W x = _ at hx
    rw [hx,Finset.sum_eq_single j]
    · simp [hd j,V]
    · intro i _ hi
      simp [hd i,hi]
    · simp
  have hz : ∀ᵐ x ∂(volume : Measure Cell), (0 : CellL2) x = 0 :=
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)
  change W = 0 ↔ V = 0
  constructor
  · intro hW
    rw [hW] at hg
    have hvanish : ∀ᵐ x ∂(volume : Measure Cell), V (F x) = 0 := by
      filter_upwards [hg,hz,P.phase_unit] with x hx hzero hunit
      have hphase : P.phase x ≠ 0 := by
        intro h
        simp [h] at hunit
      exact (mul_eq_zero.mp (hx.symm.trans hzero)).resolve_left hphase
    apply Lp.ext
    filter_upwards [hG.ae hvanish,hz] with y hy hzero
    change V (F (G y)) = 0 at hy
    rw [hFG] at hy
    exact hy.trans hzero.symm
  · intro hV
    rw [hV] at hg
    apply Lp.ext
    filter_upwards [hg,hF.ae hz,hz] with x hx hgx hzero
    change (0 : CellL2) (F x) = 0 at hgx
    rw [hx,hgx,mul_zero,hzero]

/-- A density multiplication with zero passive derivative preserves
the corresponding zero-gradient sector in both directions. -/
theorem graphMultiplier_passiveGrad_eq_zero_iff
    (k : Phase) (M : CellL2 →L[ℂ] CellL2) (D : Fin 3 → CellL2 →L[ℂ] CellL2)
    (G : formGraph k →L[ℂ] formGraph k) (hG : GraphMultiplier k M D G)
    (hM : Function.Injective M) (j : Fin 3) (hD : D j = 0) (u : formGraph k) :
    formGraphGrad k j (G u) = 0 ↔ formGraphGrad k j u = 0 := by
  rw [hG.grad,hD,zero_apply,add_zero]
  exact ⟨fun h => hM (h.trans (map_zero M).symm),fun h => h ▸ map_zero M⟩

/-- The source mass is controlled by the squared normalized density.
This estimate is uniform whenever the ratio of these two weights is. -/
theorem norm_graphPullback_le_densityMultiplier
    {F : Cell → Cell} {D A B : Field} {J ρ : Cell → ℝ}
    (H : ConductivityChange F D A B J ρ) {k q : Phase}
    (P : FibreCoordinatePullback F D k q) (hρ : BoundedPotential ρ)
    (f : Cell → ℝ) (hf : SmoothPeriodicScalar (fun x => (f x : ℂ))) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂(volume : Measure Cell), ρ x ≤ C^2*f x^2)
    (u : formGraph q) :
    ‖formGraphValue k (P.map u)‖ ≤ C*‖smoothL2Mul (fun x => (f x : ℂ)) hf (formGraphValue q u)‖ := by
  let v := formGraphValue q u
  let y := smoothL2Mul (fun x => (f x : ℂ)) hf v
  have hy : ∀ᵐ x ∂(volume : Measure Cell), y x = (f x : ℂ)*v x :=
    continuousScalarL2Mul_ae ⟨_,hf.continuous⟩ v
  have hY : ‖y‖^2 = ∫ x, ‖y x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner y y)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (y x)).symm
  have hMass : ‖formGraphValue k (P.map u)‖^2 = ∫ x, ρ x*‖v x‖^2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),H.mass_pullback P hρ u u]
    exact (potentialOperator_re_eq_weighted_integral ρ hρ v).2
  change ‖formGraphValue k (P.map u)‖ ≤ C*‖y‖
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [hMass,mul_pow,hY,← integral_const_mul]
  apply integral_mono_ae (potentialOperator_re_eq_weighted_integral ρ hρ v).1
    (((Lp.memLp y).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)
  filter_upwards [hbound,hy] with x hx hxy
  rw [hxy,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- An axial optical chart gives the exact physical weak, mass and
potential pairings on the graph. These identities act on arbitrary
vectors rather than selecting a witness at each spectral parameter. -/
theorem axialOptical_rankOne_graphPullback
    {j : ℝ → ℝ} {chart : AxialOpticalChart j} {J : Cell → ℝ}
    (D : AxialOpticalDisplacement chart J) (α : Cell → ℝ) (k : Phase) :
    let a := axialOpticalTransportedProfile D.ψ J α
    let ρ := displacementJacobian D.ψ
    ∃ P : FibreCoordinatePullback (displacementMap D.χ) (displacementMatrix D.χ) k k,
      ConductivityChange (displacementMap D.χ) (displacementMatrix D.χ)
        (rankOneAxialField α) (rankOneAxialField (ρ*a)) (displacementJacobian D.χ) ρ ∧
      (∀ i : Fin 3, i ≠ 0 → ∀ u : formGraph k,
        formGraphGrad k i (P.map u) = 0 ↔ formGraphGrad k i u = 0) ∧
      ∀ (V : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential (V ∘ displacementMap D.ψ))
        (E : ℝ) (v u : formGraph k),
        weakForm (rankOneAxialField α) (formGraphEquiv k (P.map v)) (formGraphEquiv k (P.map u)) +
          inner ℂ (formGraphValue k (P.map v)) ((potentialOperator V hV) (formGraphValue k (P.map u))) -
          (E : ℂ)*inner ℂ (formGraphValue k (P.map v)) (formGraphValue k (P.map u)) =
        weakForm (rankOneAxialField (ρ*a)) (formGraphEquiv k v) (formGraphEquiv k u) +
          inner ℂ (formGraphValue k v) ((potentialOperator ρ (continuous_boundedPotential
            D.smooth_inverse.jacobian_continuous)).comp
            (potentialOperator (V ∘ displacementMap D.ψ) hW - (E : ℂ) • 1) (formGraphValue k u)) := by
  let a := axialOpticalTransportedProfile D.ψ J α
  let ρ := displacementJacobian D.ψ
  let hρ := continuous_boundedPotential D.smooth_inverse.jacobian_continuous
  let A := rankOneAxialField α
  let C := rankOneAxialField (ρ*a)
  have hinverse := opticalMap_left D.left
  have hcfg : ConductivityChange (displacementMap D.χ) (displacementMatrix D.χ)
      A C (displacementJacobian D.χ) ρ := by
    refine ⟨D.smooth_forward.integral_substitution ⟨D.left.injective,D.right.surjective⟩,
      Eventually.of_forall (inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left),
      Eventually.of_forall ?_⟩
    intro x i l
    have hsum :
        (∑ p, ∑ r, displacementMatrix D.χ x i p * A x p r * displacementMatrix D.χ x l r) =
          displacementMatrix D.χ x i 0 * α x * displacementMatrix D.χ x l 0 := by
      rw [Finset.sum_eq_single 0 (fun p _ hp => by simp [A,rankOneAxialField,hp])
        (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single 0 (fun r _ hr => by simp [A,rankOneAxialField,hr])
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [A,rankOneAxialField,true_and,ite_true]
    have hAx : a (displacementMap D.χ x) = (J x)^2*α x := by
      simp only [a,axialOpticalTransportedProfile,hinverse x]
    rw [hsum,D.matrix,D.matrix]
    by_cases hi : i = 0 <;> by_cases hl : l = 0
    · subst i; subst l
      simp only [C,rankOneAxialField,true_and,ite_true,Pi.mul_apply]
      rw [← mul_assoc,inverse_displacement_jacobian D.smooth_forward D.smooth_inverse D.left,one_mul,hAx]
      ring
    · simp only [C,rankOneAxialField,hi,hl,and_false,ite_false,mul_zero]
    · simp only [C,rankOneAxialField,hi,hl,false_and,ite_false,zero_mul,mul_zero]
    · simp only [C,rankOneAxialField,hi,hl,false_and,ite_false,zero_mul,mul_zero]
  have hBoundχ := opticalMap_bounded D.smooth_forward D.smooth_inverse D.left D.right
  have hBoundψ := opticalMap_bounded D.smooth_inverse D.smooth_forward D.right D.left
  obtain ⟨P⟩ := exists_fibreCoordinatePullback_of_bounded_displacements k D.χ D.ψ
    D.smooth_forward.complex_coord D.smooth_inverse.complex_coord
    (displacementMatrix D.χ) (displacementMatrix D.ψ)
    (continuous_boundedField D.smooth_forward.matrix_continuous)
    (continuous_boundedField D.smooth_inverse.matrix_continuous)
    D.smooth_forward.matrix_complex D.smooth_inverse.matrix_complex
    hBoundχ hBoundψ
    hinverse (opticalMap_left D.right) (opticalMap_shift D.left)
  refine ⟨P,hcfg,?_,?_⟩
  · intro i hi u
    refine graphPullback_passiveGrad_eq_zero_iff P hBoundχ.quasiMeasurePreserving
      hBoundψ.quasiMeasurePreserving (opticalMap_left D.right) i (Eventually.of_forall ?_) u
    intro x p
    rw [D.matrix]
    split
    · rename_i h
      subst p
      simp [hi]
    · rfl
  intro V hV hW E v u
  rw [hcfg.weakForm_pullback P v u,hcfg.mass_pullback P hρ v u,
    hcfg.potential_pullback P hρ V _ hV hW (Eventually.of_forall fun x => by
      exact congrArg V (hinverse x).symm) v u]
  simp only [ContinuousLinearMap.comp_apply,sub_apply,smul_apply,one_apply_eq_self,map_sub,
    map_smul,inner_sub_right,inner_smul_right]
  ring

end PeriodicAcoustic.Class44
