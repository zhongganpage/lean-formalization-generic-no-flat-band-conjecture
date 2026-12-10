import PeriodicAcoustic.Class44HighEnergyRankNormalize
import PeriodicAcoustic.Class44HighEnergyRankGraphResidual
import PeriodicAcoustic.Class44PaddedCircleForm
import PeriodicAcoustic.Class41AxialChannelSwap

/-! The raw shifted circle graph embeds in the active first coordinate
without changing its mass, its weak equation, or its residual norm. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Pad a circle phase with two zero phases, keeping the last coordinate active. -/
def circleLastPhase (b : ℝ) : Phase := ![0,0,b]

/-- Pad a circle phase with two zero phases, keeping the first coordinate active. -/
def circleFirstPhase (b : ℝ) : Phase := swapAxialLast (circleLastPhase b)

private theorem formGraphValue_injective (k : Phase) : Function.Injective (formGraphValue k) := by
  intro u v huv
  apply sub_eq_zero.mp
  exact formGraph_zero_of_value_zero k (u-v) (by rw [map_sub,huv,sub_self])

private theorem mFourierCoeff_zero (n : Index) : mFourierCoeff (0 : CellL2) n = 0 := by
  rw [← coefficientCLM_apply,map_zero]

/-- The fixed-label circle value lift preserves the ordinary mass norm. -/
theorem paddedCircleValueLift_norm (m : ℤ) (u : LayeredCircleL2) :
    ‖paddedCircleValueLift m u‖ = ‖u‖ := by
  have h := paddedCircleValue_inner_restrict_right m (paddedCircleValueLift m u)
    (paddedCircleValueLift m u) (paddedCircleValueLift_support m u)
  rw [paddedCircleValue_restrict_lift] at h
  have he := congrArg (@RCLike.re ℂ _) h
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ),← norm_sq_eq_re_inner (𝕜 := ℂ)] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

/-- Include the shifted circle graph in the active axial coordinate. -/
def axialCircleGraphLift (b : ℝ) : ShiftedCircleGraph b →ₗ[ℂ] formGraph (circleFirstPhase b) where
  toFun u := (formGraphEquiv _).symm (swapAxialLastForm rfl (paddedCircleFormLift (circleLastPhase b) 0 u))
  map_add' u v := by
    apply formGraphValue_injective
    change swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b (u+v))) =
      swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b u)) +
        swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b v))
    rw [map_add,map_add,map_add]
  map_smul' c u := by
    apply formGraphValue_injective
    change swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b (c • u))) =
      c • swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b u))
    rw [map_smul,map_smul,map_smul]

theorem axialCircleGraphLift_norm (b : ℝ) (u : ShiftedCircleGraph b) :
    ‖formGraphValue _ (axialCircleGraphLift b u)‖ = ‖shiftedCircleValue b u‖ := by
  change ‖swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b u))‖ = _
  rw [swapAxialLastL2.norm_map,paddedCircleValueLift_norm]

theorem axialCircleGraphLift_injective (b : ℝ) : Function.Injective (axialCircleGraphLift b) := by
  intro u v huv
  apply shiftedCircleValue_injective b
  have h := congrArg (formGraphValue (circleFirstPhase b)) huv
  change swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b u)) =
    swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b v)) at h
  rw [← paddedCircleValue_restrict_lift 0 (shiftedCircleValue b u),
    ← paddedCircleValue_restrict_lift 0 (shiftedCircleValue b v),swapAxialLastL2.injective h]

theorem axialCircleGraphLift_passive (b : ℝ) (u : ShiftedCircleGraph b)
    (i : Fin 3) (hi : i ≠ 0) : formGraphGrad _ i (axialCircleGraphLift b u) = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr,mFourierBasis_repr]
  change mFourierCoeff ((formGraphEquiv _ (axialCircleGraphLift b u)).grad i) n =
    mFourierCoeff (0 : CellL2) n
  rw [(formGraphEquiv _ (axialCircleGraphLift b u)).grad_coeff,mFourierCoeff_zero]
  change (momentum (circleFirstPhase b) n i : ℂ)*
    mFourierCoeff (swapAxialLastL2 (paddedCircleValueLift 0 (shiftedCircleValue b u))) n = 0
  rw [swapAxialLastL2_coeff,paddedCircleValueLift_coeff,swapAxialLast_zero,swapAxialLast_one]
  split
  · rename_i hn
    fin_cases i <;> simp_all [circleFirstPhase,circleLastPhase,momentum]
  · simp

theorem axialProfile_eq_circle (F : UnitAddCircle → ℝ) :
    axialProfile (fun z : ℝ => F (z : UnitAddCircle)) = fun x : Cell => F (x 0) := by
  have hper : Function.Periodic (fun z : ℝ => F (z : UnitAddCircle)) 1 := by
    intro z
    simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  funext x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  exact axialProfile_lift _ hper y

/-- A raw circle residual is carried to the active first-coordinate
rank-one equation, against every padded form-domain test. -/
theorem axialCircleGraphLift_weakResidual (F V : UnitAddCircle → ℝ)
    (hF : Continuous F) (hV : Continuous V) (b E : ℝ)
    (u : ShiftedCircleGraph b) (r : LayeredCircleL2)
    (hEq : ∀ v : ShiftedCircleGraph b,
      inner ℂ (shiftedCircleMomentum b v) (layeredCirclePotential F hF (shiftedCircleMomentum b u)) +
        inner ℂ (shiftedCircleValue b v) (layeredCirclePotential V hV (shiftedCircleValue b u)) -
        (E : ℂ)*inner ℂ (shiftedCircleValue b v) (shiftedCircleValue b u) =
      inner ℂ (shiftedCircleValue b v) r) :
    let k := circleFirstPhase b
    let z := axialCircleGraphLift b u
    let f := swapAxialLastL2 (paddedCircleValueLift 0 r)
    ‖f‖ = ‖r‖ ∧ ∀ v : formGraph k,
      weakForm (rankOneAxialField (fun x => F (x 0))) (formGraphEquiv k v) (formGraphEquiv k z) +
        inner ℂ (formGraphValue k v) (potentialOperator (fun x => V (x 0))
          (continuous_boundedPotential (hV.comp (continuous_apply 0))) (formGraphValue k z)) -
        (E : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k z) = inner ℂ (formGraphValue k v) f := by
  dsimp only
  refine ⟨(swapAxialLastL2.norm_map _).trans (paddedCircleValueLift_norm 0 r),?_⟩
  intro v
  let k₀ := circleLastPhase b
  let k := circleFirstPhase b
  let old := swapAxialLastForm (swapAxialLast_swapAxialLast k₀).symm (formGraphEquiv k v)
  let new := paddedCircleFormLift k₀ 0 u
  have hOld : formGraphEquiv k v = swapAxialLastForm rfl old :=
    FormVector.val_injective _ ((swapAxialLastL2_swapAxialLastL2 _).symm)
  have hNew : formGraphEquiv k (axialCircleGraphLift b u) = swapAxialLastForm rfl new :=
    (formGraphEquiv _).apply_symm_apply _
  have hSupport : PaddedChannelSupport 0 new.val := paddedCircleValueLift_support 0 _
  have hWeak := (rankOneLast_weakForm F hF old new).trans
    (paddedCirclePotential_pairing 0 F hF (old.grad 2) (new.grad 2)
      (paddedChannelSupport_grad 0 new hSupport 2))
  have hQ := paddedCirclePotential_pairing 0 V hV old.val new.val hSupport
  have hVeq : ((fun x : Cell => V (x 2)) ∘ swapAxialLast) = fun x => V (x 0) := by
    funext x
    simp only [Function.comp_apply,swapAxialLast_two]
  change weakForm (rankOneAxialField (fun x => F (x 0))) (formGraphEquiv k v)
      (formGraphEquiv k (axialCircleGraphLift b u)) +
      inner ℂ (formGraphEquiv k v).val
        (potentialOperator _ _ (formGraphEquiv k (axialCircleGraphLift b u)).val) -
      (E : ℂ)*inner ℂ (formGraphEquiv k v).val (formGraphEquiv k (axialCircleGraphLift b u)).val =
      inner ℂ (formGraphEquiv k v).val (swapAxialLastL2 (paddedCircleValueLift 0 r))
  rw [hOld,hNew]
  have hKinetic : weakForm (rankOneAxialField (fun x => F (x 0)))
      (swapAxialLastForm (k := circleFirstPhase b) rfl old)
      (swapAxialLastForm (k := circleFirstPhase b) rfl new) =
      weakForm (rankOneLastField (fun x => F (x 2))) old new := by
    have hp := swapAxialLastForm_weakForm (rankOneLastField fun x => F (x 2))
      (k := circleFirstPhase b) rfl old new
    let A₁ : Field := fun x i j => rankOneLastField (fun z => F (z 2)) (swapAxialLast x)
      (Equiv.swap (0 : Fin 3) 2 i) (Equiv.swap (0 : Fin 3) 2 j)
    change weakForm A₁ _ _ = _ at hp
    have hA₁ : A₁ = rankOneAxialField (fun x => F (x 0)) := by
      funext x i j
      fin_cases i <;> fin_cases j <;> rfl
    rwa [hA₁] at hp
  change weakForm (rankOneAxialField (fun x => F (x 0)))
      (swapAxialLastForm (k := circleFirstPhase b) rfl old)
      (swapAxialLastForm (k := circleFirstPhase b) rfl new) + inner ℂ (swapAxialLastL2 old.val)
      (potentialOperator _ _ (swapAxialLastL2 new.val)) -
      (E : ℂ)*inner ℂ (swapAxialLastL2 old.val) (swapAxialLastL2 new.val) =
      inner ℂ (swapAxialLastL2 old.val) (swapAxialLastL2 (paddedCircleValueLift 0 r))
  rw [hKinetic,hWeak]
  have hQP (w : CellL2) : potentialOperator (fun x => V (x 0))
      (continuous_boundedPotential (hV.comp (continuous_apply 0))) (swapAxialLastL2 w) =
      swapAxialLastL2 (potentialOperator (fun x => V (x 2))
        (continuous_boundedPotential (hV.comp (continuous_apply 2))) w) := by
    have hB := continuous_boundedPotential (hV.comp (continuous_apply 0))
    have hB' : BoundedPotential ((fun x : Cell => V (x 2)) ∘ swapAxialLast) := hVeq.symm ▸ hB
    have he := (swapAxialLastL2_potential _ (continuous_boundedPotential (hV.comp (continuous_apply 2)))
      hB' w).symm
    exact he
  rw [hQP,swapAxialLastL2.inner_map_map,swapAxialLastL2.inner_map_map,swapAxialLastL2.inner_map_map,hQ]
  let R := layeredChannelRestriction 0 0 0
  have hMass : inner ℂ old.val new.val = inner ℂ (R old.val) (R new.val) := by
    calc
      _ = inner ℂ old.val (R.adjoint (R new.val)) :=
        congrArg (inner ℂ old.val) (paddedCircleValue_lift_restrict 0 new.val hSupport).symm
      _ = _ := ContinuousLinearMap.adjoint_inner_right R old.val (R new.val)
  have hGradNew : R (new.grad 2) = shiftedCircleMomentum b u :=
    paddedCircleValue_restrict_lift 0 _
  have hValueNew : R new.val = shiftedCircleValue b u := paddedCircleValue_restrict_lift 0 _
  rw [hMass,show paddedCircleValueLift 0 r = R.adjoint r from rfl,ContinuousLinearMap.adjoint_inner_right]
  rw [show layeredChannelRestriction 0 0 0 = R from rfl,hGradNew,hValueNew]
  exact hEq (paddedCircleFormRestriction 0 old)

set_option maxHeartbeats 1000000 in
/-- The full above-barrier circle shell fits in a uniformly thick free
Fourier band after the fixed optical transformation. The input can be
any finite or infinite linear subspace with the indicated uniform
centered residual estimate, so the output bounds the entire rank. -/
theorem exists_layeredEnergy_circleRank_le_freeBand
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmax Flo Fhi L : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ q E : ℝ, 0 < E → q^2*Bmax ≤ E/2 → ∀ b : ℝ,
      let e := E*opticalLength (fun z : ℝ => F (z : UnitAddCircle))
        (layeredEnergyWeight (fun z : ℝ => B (z : UnitAddCircle)) (q^2/E))^2
      ∀ {X : Type*} [AddCommGroup X] [Module ℂ X]
        (T : X →ₗ[ℂ] ShiftedCircleGraph b), Function.Injective T →
        (∀ u, ∃ r : LayeredCircleL2, ‖r‖ ≤ L*‖shiftedCircleValue b (T u)‖ ∧
          ∀ v : ShiftedCircleGraph b,
            inner ℂ (shiftedCircleMomentum b v) (layeredCirclePotential F hF (shiftedCircleMomentum b (T u))) +
              inner ℂ (shiftedCircleValue b v) (layeredCirclePotential (fun z => q^2*B z)
                (continuous_const.mul hB) (shiftedCircleValue b (T u))) -
              (E : ℂ)*inner ℂ (shiftedCircleValue b v) (shiftedCircleValue b (T u)) =
            inner ℂ (shiftedCircleValue b v) r) →
        ∃ S : Finset ℤ, Module.finrank ℂ X ≤ S.card ∧
          ∀ j ∈ S, |(b+2*Real.pi*(j : ℝ))^2-e| ≤ K := by
  let F' (z : ℝ) := F (z : UnitAddCircle)
  let B' (z : ℝ) := B (z : UnitAddCircle)
  have hper (V : UnitAddCircle → ℝ) : Function.Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 := by
    intro z
    simp only [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  obtain ⟨K₀,hK₀,hN⟩ := exists_layeredEnergy_rankOneGraph_normalized F' B' hFs hBs
    (hper F) (hper B) hFlo (fun z => hFbounds _) hBmaxPos (fun z => hB0 _) (fun z => hBmax _)
  let c := Real.sqrt (2/Flo)
  let K := c^2*L+K₀+1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  intro q E hE hq b
  dsimp only
  intro X _ _ T hT hRaw
  let e := E*opticalLength F' (layeredEnergyWeight B' (q^2/E))^2
  let k := circleFirstPhase b
  let V : UnitAddCircle → ℝ := fun z => q^2*B z
  have hV : Continuous V := continuous_const.mul hB
  obtain ⟨hV₀,W,hW,hOpt⟩ := hN q E hE hq
  obtain ⟨N,hPass,hMass,hPair⟩ := hOpt k
  let T₀ := (axialCircleGraphLift b).comp T
  let T₁ := (formGraphValue k).toLinearMap.comp (N.toLinearMap.comp T₀)
  have hT₁ : Function.Injective T₁ :=
    (formGraphValue_injective k).comp (N.injective.comp ((axialCircleGraphLift_injective b).comp hT))
  have hFinite : Set.Finite {j : ℤ | |(b+2*Real.pi*(j : ℝ))^2-e| ≤ K} := by
    apply (finite_layeredFreeKinetic_sublevel (p := 2*Real.pi) (ν := 1) (by positivity) zero_lt_one b (e+K)).subset
    intro i hi
    change |(b+2*Real.pi*(i : ℝ))^2-e| ≤ K at hi
    have hm := (abs_le.mp hi).2
    change (1 : ℝ)^2*(b+2*Real.pi*(i : ℝ))^2 ≤ e+K
    norm_num
    linarith only [hm]
  let S := hFinite.toFinset
  let φ : ℤ ↪ Index := ⟨fun j => ![j,0,0],fun a b h => congrFun h 0⟩
  have hPhase₀ : k 0 = b := by simp [k,circleFirstPhase,circleLastPhase]
  have hPhase (i : Fin 3) (hi : i ≠ 0) : k i = 0 := by
    fin_cases i
    · exact (hi rfl).elim
    · rfl
    · rfl
  have hSupplement (u : X) (i : Index) (hi : i ∉ S.map φ)
      (hBand : |(momentum k i 0)^2-e| ≤ K) : mFourierBasis.repr (T₁ u) i = 0 := by
    have hz (j : Fin 3) (hj : j ≠ 0) (hj' : i j ≠ 0) : mFourierBasis.repr (T₁ u) i = 0 := by
      have hzero := (hPass j hj (T₀ u)).mpr (axialCircleGraphLift_passive b (T u) j hj)
      have hm := congrArg (fun f : CellL2 => mFourierCoeff f i) hzero
      change mFourierCoeff ((formGraphEquiv k (N (T₀ u))).grad j) i = _ at hm
      rw [(formGraphEquiv k (N (T₀ u))).grad_coeff,mFourierCoeff_zero] at hm
      have hMomentum : momentum k i j ≠ 0 := by
        simp only [momentum,hPhase j hj,add_zero]
        exact mul_ne_zero (by positivity) (by exact_mod_cast hj')
      rw [mFourierBasis_repr]
      exact (mul_eq_zero.mp hm).resolve_left (Complex.ofReal_ne_zero.mpr hMomentum)
    by_cases h₁ : i 1 = 0
    · by_cases h₂ : i 2 = 0
      · have hIndex : φ (i 0) = i := by
          funext j
          fin_cases j
          · rfl
          · exact h₁.symm
          · exact h₂.symm
        have hIn : i 0 ∈ S := by
          apply hFinite.mem_toFinset.mpr
          change |(b+2*Real.pi*(i 0 : ℝ))^2-e| ≤ K
          simpa only [momentum,hPhase₀,add_comm] using hBand
        exact (hi (Finset.mem_map.mpr ⟨i 0,hIn,hIndex⟩)).elim
      · exact hz 2 (by decide) h₂
    · exact hz 1 (by decide) h₁
  have hRow (u : X) : ∃ f, DiagonalResidualRow mFourierBasis (fun n => (momentum k n 0)^2) W e
      (T₁ u) f ∧ ‖f‖ ≤ (c^2*L)*‖T₁ u‖ := by
    obtain ⟨r,hr,hEq⟩ := hRaw u
    obtain ⟨hRn,hCentered⟩ := axialCircleGraphLift_weakResidual F V hF hV b E (T u) r hEq
    have hA : rankOneAxialField (axialProfile F') = rankOneAxialField (fun x => F (x 0)) :=
      congrArg rankOneAxialField (axialProfile_eq_circle F)
    have hPot : potentialOperator (axialProfile (fun z => q^2*B' z)) hV₀ =
        potentialOperator (fun x => V (x 0)) (continuous_boundedPotential (hV.comp (continuous_apply 0))) := by
      have hGeneral {U₁ U₂ : Cell → ℝ} (h₁ : BoundedPotential U₁) (h₂ : BoundedPotential U₂)
          (he : U₁ = U₂) : potentialOperator U₁ h₁ = potentialOperator U₂ h₂ := by
        subst U₂
        rfl
      exact hGeneral _ _ (axialProfile_eq_circle V)
    rw [← hA,← hPot] at hCentered
    have hr' : ‖swapAxialLastL2 (paddedCircleValueLift 0 r)‖ ≤ L*‖formGraphValue k (T₀ u)‖ := by
      change _ ≤ L*‖formGraphValue (circleFirstPhase b) (axialCircleGraphLift b (T u))‖
      rw [hRn,axialCircleGraphLift_norm]
      exact hr
    exact exists_rankOneFourierResidual_of_graphCongruence _ _ _ E e N (Real.sqrt_nonneg _) hL hMass
      hPair hr' hCentered
  refine ⟨S,?_,fun j hj => hFinite.mem_toFinset.mp hj⟩
  rw [← Finset.card_map (f := φ) (s := S)]
  exact finrank_le_finset_of_residual mFourierBasis _ W T₁ hT₁ (by positivity : 0 ≤ c^2*L)
    (show c^2*L+‖W‖ < K by dsimp only [K]; linarith only [hW]) (S.map φ) hSupplement hRow

end PeriodicAcoustic.Class44
