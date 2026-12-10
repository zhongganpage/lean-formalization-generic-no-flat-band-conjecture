import PeriodicAcoustic.Class44HighEnergyRankCircle
import PeriodicAcoustic.Class44LowEnergyRankOptical
import PeriodicAcoustic.Class41CircleIntegralForm

/-! Restrict the fixed optical graph normalization to the shifted
one-dimensional form domain. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class37 Class38 Class39 Class41

attribute [local instance] circleHaarMeasureSpace

/-- The circle lift identifies the whole passive-zero graph, not just
individual eigenvectors. -/
theorem mem_axialCircleGraphLift_range_iff (b : ℝ) (x : formGraph (circleFirstPhase b)) :
    x ∈ (axialCircleGraphLift b).range ↔
      ∀ i : Fin 3, i ≠ 0 → formGraphGrad (circleFirstPhase b) i x = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ i hi
    exact axialCircleGraphLift_passive b u i hi
  · intro hx
    let k₀ : Phase := ![0,0,b]
    let k := circleFirstPhase b
    let u := formGraphEquiv k x
    let old := swapAxialLastForm (swapAxialLast_swapAxialLast k₀).symm u
    have hZero (i : Fin 3) (hi : i ≠ 2) : old.grad i = 0 := by
      change swapAxialLastL2 (u.grad (Equiv.swap (0 : Fin 3) 2 i)) = 0
      have hj : Equiv.swap (0 : Fin 3) 2 i ≠ 0 := by
        intro hh
        apply hi
        exact (Equiv.swap (0 : Fin 3) 2).injective (hh.trans (Equiv.swap_apply_right _ _).symm)
      change swapAxialLastL2 (formGraphGrad k (Equiv.swap (0 : Fin 3) 2 i) x) = 0
      rw [hx _ hj,map_zero]
    have hSupp : PaddedChannelSupport 0 old.val := by
      have hz (n : Index) (i : Fin 3) (hi : i ≠ 2) (hn : n i ≠ 0) :
          mFourierCoeff old.val n = 0 := by
        have h := old.grad_coeff i n
        rw [hZero i hi, ← coefficientCLM_apply n 0, map_zero] at h
        have hPhase : k₀ i = 0 := by fin_cases i <;> simp_all [k₀]
        have hMomentum : (momentum k₀ n i : ℂ) ≠ 0 := by
          rw [momentum,hPhase,add_zero]
          exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn))
        exact (mul_eq_zero.mp h.symm).resolve_left hMomentum
      intro n hn
      rcases hn with hn | hn
      · exact hz n 0 (by decide) hn
      · exact hz n 1 (by decide) hn
    refine ⟨paddedCircleFormRestriction 0 old,?_⟩
    apply (formGraphEquiv k).injective
    change swapAxialLastForm rfl (paddedCircleFormLift k₀ 0 (paddedCircleFormRestriction 0 old)) = u
    rw [paddedCircleForm_lift_restrict 0 old hSupp]
    exact FormVector.val_injective k (swapAxialLastL2_swapAxialLastL2 _)

/-- Raw circle pairings are the first-coordinate rank-one pairings
on the lifted graph. -/
theorem axialCircleGraphLift_raw_pairing (F V : UnitAddCircle → ℝ)
    (hF : Continuous F) (hV : Continuous V) (b : ℝ) (v u : ShiftedCircleGraph b) :
    let k := circleFirstPhase b
    let x := axialCircleGraphLift b v
    let y := axialCircleGraphLift b u
    weakForm (rankOneAxialField (fun x => F (x 0))) (formGraphEquiv k x) (formGraphEquiv k y) +
      inner ℂ (formGraphValue k x) (potentialOperator (fun x => V (x 0))
        (continuous_boundedPotential (hV.comp (continuous_apply 0))) (formGraphValue k y)) =
      inner ℂ (shiftedCircleMomentum b v) (layeredCirclePotential F hF (shiftedCircleMomentum b u)) +
      inner ℂ (shiftedCircleValue b v) (layeredCirclePotential V hV (shiftedCircleValue b u)) := by
  dsimp only
  let k₀ : Phase := ![0,0,b]
  let k := circleFirstPhase b
  let old := paddedCircleFormLift k₀ 0 v
  let new := paddedCircleFormLift k₀ 0 u
  have hOld : formGraphEquiv k (axialCircleGraphLift b v) = swapAxialLastForm rfl old :=
    (formGraphEquiv _).apply_symm_apply _
  have hNew : formGraphEquiv k (axialCircleGraphLift b u) = swapAxialLastForm rfl new :=
    (formGraphEquiv _).apply_symm_apply _
  have hSupport : PaddedChannelSupport 0 new.val := paddedCircleValueLift_support 0 _
  have hWeak := (rankOneLast_weakForm F hF old new).trans
    (paddedCirclePotential_pairing 0 F hF (old.grad 2) (new.grad 2)
      (paddedChannelSupport_grad 0 new hSupport 2))
  have hQ := paddedCirclePotential_pairing 0 V hV old.val new.val hSupport
  have hKinetic : weakForm (rankOneAxialField (fun x => F (x 0)))
      (swapAxialLastForm (k := k) rfl old) (swapAxialLastForm (k := k) rfl new) =
      weakForm (rankOneLastField (fun x => F (x 2))) old new := by
    have hp := swapAxialLastForm_weakForm (rankOneLastField fun x => F (x 2))
      (k := k) rfl old new
    let C : Field := fun x i j => rankOneLastField (fun z => F (z 2)) (swapAxialLast x)
      (Equiv.swap (0 : Fin 3) 2 i) (Equiv.swap (0 : Fin 3) 2 j)
    change weakForm C _ _ = _ at hp
    have hC : C = rankOneAxialField (fun x => F (x 0)) := by
      funext x i j
      fin_cases i <;> fin_cases j <;> rfl
    rwa [hC] at hp
  have hPot (w : CellL2) : potentialOperator (fun x => V (x 0))
      (continuous_boundedPotential (hV.comp (continuous_apply 0))) (swapAxialLastL2 w) =
      swapAxialLastL2 (potentialOperator (fun x => V (x 2))
        (continuous_boundedPotential (hV.comp (continuous_apply 2))) w) := by
    have hVeq : ((fun x : Cell => V (x 2)) ∘ swapAxialLast) = fun x => V (x 0) := by
      funext x
      simp only [Function.comp_apply,swapAxialLast_two]
    let hB := continuous_boundedPotential (hV.comp (continuous_apply 0))
    have hB' : BoundedPotential ((fun x : Cell => V (x 2)) ∘ swapAxialLast) := hVeq.symm ▸ hB
    exact (swapAxialLastL2_potential _ (continuous_boundedPotential (hV.comp (continuous_apply 2)))
      hB' w).symm
  rw [hOld,hNew]
  change weakForm (rankOneAxialField (fun x => F (x 0)))
      (swapAxialLastForm (k := k) rfl old) (swapAxialLastForm (k := k) rfl new) +
    inner ℂ (swapAxialLastL2 old.val)
      (potentialOperator _ _ (swapAxialLastL2 new.val)) = _
  rw [hKinetic,hWeak,hPot,swapAxialLastL2.inner_map_map,hQ]
  let R := layeredChannelRestriction 0 0 0
  change inner ℂ (R (paddedCircleValueLift 0 (shiftedCircleMomentum b v)))
      (layeredCirclePotential F hF (R (paddedCircleValueLift 0 (shiftedCircleMomentum b u)))) +
    inner ℂ (R (paddedCircleValueLift 0 (shiftedCircleValue b v)))
      (layeredCirclePotential V hV (R (paddedCircleValueLift 0 (shiftedCircleValue b u)))) = _
  simp only [R,paddedCircleValue_restrict_lift]


/-- The fixed optical map on the circle preserves the entire form graph,
with the same mass scale for every source-channel momentum. -/
theorem exists_layeredLow_circleGraph_normalized
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (q b : ℝ) :
    let F' (z : ℝ) := F (z : UnitAddCircle)
    let B' (z : ℝ) := B (z : UnitAddCircle)
    let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
      fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
    let S := layeredLowOpticalScale F'
    let W := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
    let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
    let hW := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
    let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
    let V := fun z : UnitAddCircle => q^2*B z
    let hV := continuous_const.mul hB
    ∃ T : ShiftedCircleGraph b ≃ₗ[ℂ] ShiftedCircleGraph b,
      (∀ u, shiftedCircleMass (T u) = (1/S)*shiftedCircleMass u) ∧
      (∀ u, shiftedCircleQuadratic 1 (q^2) W U hW hU (T u) =
        (inner ℂ (shiftedCircleMomentum b u) (layeredCirclePotential F hF (shiftedCircleMomentum b u)) +
          inner ℂ (shiftedCircleValue b u) (layeredCirclePotential V hV (shiftedCircleValue b u))).re) := by
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  let per (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let S := layeredLowOpticalScale F'
  let W := layeredLowCircleCorrection F' hFs (per F) (fun z => hFpos z)
  let U := layeredLowCircleB F' B' hFs (per F) (fun z => hFpos z)
  let hW := layeredLowCircleCorrection_continuous F' hFs (per F) (fun z => hFpos z)
  let hU := layeredLowCircleB_continuous F' B' hFs hBs (per F) (per B) (fun z => hFpos z)
  let V := fun z : UnitAddCircle => q^2*B z
  let hV : Continuous V := continuous_const.mul hB
  let Vnorm := fun z : UnitAddCircle => W z+q^2*U z
  let hVnorm : Continuous Vnorm := hW.add (continuous_const.mul hU)
  have hV₃ : BoundedPotential (axialProfile (fun z : ℝ => q^2*B' z)) := by
    change BoundedPotential (axialProfile (fun z : ℝ => V (z : UnitAddCircle)))
    rw [axialProfile_eq_circle]
    exact continuous_boundedPotential (hV.comp (continuous_apply 0))
  obtain ⟨hQ,hN⟩ := exists_layeredLow_rankOneGraph_normalized F' B' hFs hBs (per F) (per B)
    (fun z => hFpos z) q hV₃
  obtain ⟨N,hPassive,hMass,hPair⟩ := hN (circleFirstPhase b)
  let C := (axialCircleGraphLift b).range
  let lift := LinearEquiv.ofInjective (axialCircleGraphLift b) (axialCircleGraphLift_injective b)
  have hPres (u : formGraph (circleFirstPhase b)) : N u ∈ C ↔ u ∈ C := by
    simp only [C,mem_axialCircleGraphLift_range_iff]
    exact ⟨fun h i hi => (hPassive i hi u).mp (h i hi), fun h i hi => (hPassive i hi u).mpr (h i hi)⟩
  let NN : C →ₗ[ℂ] C := (N.toLinearMap.comp C.subtype).codRestrict C
    (fun u => (hPres u).mpr u.property)
  let NC : C ≃ₗ[ℂ] C := LinearEquiv.ofBijective NN ⟨fun u v h =>
    Subtype.ext (N.injective (congrArg Subtype.val h)),fun u => by
      have hu : N.symm u ∈ C := by
        apply (hPres _).mp
        simpa only [LinearEquiv.apply_symm_apply] using u.property
      exact ⟨⟨N.symm u,hu⟩,Subtype.ext (N.apply_symm_apply _)⟩⟩
  let T := (lift.trans NC).trans lift.symm
  have hLift (u : ShiftedCircleGraph b) : axialCircleGraphLift b (T u) = N (axialCircleGraphLift b u) :=
    congrArg Subtype.val (lift.apply_symm_apply (NC (lift u)))
  refine ⟨T,?_,?_⟩
  · intro u
    change ‖shiftedCircleValue b (T u)‖^2 = (1/S)*‖shiftedCircleValue b u‖^2
    rw [← axialCircleGraphLift_norm b (T u),hLift,hMass,axialCircleGraphLift_norm]
  · intro u
    have hOld := axialCircleGraphLift_raw_pairing F V hF hV b u u
    have hNew := axialCircleGraphLift_raw_pairing (fun _ => (1:ℝ)) Vnorm continuous_const hVnorm b (T u) (T u)
    dsimp only at hOld hNew
    rw [hLift] at hNew
    have hQeq := hPair (axialCircleGraphLift b u) (axialCircleGraphLift b u)
    have hAeq : axialProfile F' = fun x : Cell => F (x 0) := axialProfile_eq_circle F
    have hVeq : axialProfile (fun z : ℝ => q^2*B' z) = fun x : Cell => V (x 0) :=
      axialProfile_eq_circle V
    have hVop : potentialOperator (axialProfile (fun z : ℝ => q^2*B' z)) hV₃ =
        potentialOperator (fun x : Cell => V (x 0))
          (continuous_boundedPotential (hV.comp (continuous_apply 0))) := by
      ext w : 1
      apply Lp.ext
      filter_upwards [potentialOperator_ae _ hV₃ w, potentialOperator_ae _
        (continuous_boundedPotential (hV.comp (continuous_apply 0))) w] with x hx hy
      have hy' : (potentialOperator (fun y : Cell => V (y 0))
          (continuous_boundedPotential (hV.comp (continuous_apply 0))) w) x = (V (x 0) : ℂ)*w x := hy
      rw [hx,hy',hVeq]
    rw [hAeq,hVop] at hQeq
    have hh := hNew.symm.trans (hQeq.trans hOld)
    have hForm := congrArg Complex.re hh
    rw [shiftedCircleQuadratic_eq_kinetic_add_integral,← hForm,Complex.add_re,
      layeredCirclePotential_re_eq_integral,layeredCirclePotential_re_eq_integral]
    let g := shiftedCircleMomentum b (T u)
    have hG : ‖g‖^2 = ∫ t, ‖g t‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner g g)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
        (norm_sq_eq_re_inner (𝕜 := ℂ) (g t)).symm)
    change 1*‖g‖^2+_ = _
    rw [one_mul,hG]
    simp only [one_mul]
    rfl

end PeriodicAcoustic.Class44
