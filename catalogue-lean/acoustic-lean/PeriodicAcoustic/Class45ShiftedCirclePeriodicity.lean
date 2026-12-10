import PeriodicAcoustic.Class41ShiftedCircleChannelWidth
import PeriodicAcoustic.Class44PaddedCircleForm

/-! The last-coordinate spectral comparison may use any reciprocal
representative of the shifted circle phase. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class45

open Class37 Class41 Class44

attribute [local instance] circleHaarMeasureSpace

private theorem circleCharacter_hasLp (r : ℤ) (u : LayeredCircleL2) :
    MemLp (fun x => fourier r x*u x) 2 (volume : Measure UnitAddCircle) := by
  apply (Lp.memLp u).mul' (p := ⊤)
  exact memLp_top_of_bound (fourier r).continuous.aestronglyMeasurable 1
    (.of_forall fun x => ((fourier r).norm_coe_le_norm x).trans_eq (fourier_norm r))

private def circleCharacter (r : ℤ) (u : LayeredCircleL2) : LayeredCircleL2 :=
  (circleCharacter_hasLp r u).toLp _

private theorem circleCharacter_ae (r : ℤ) (u : LayeredCircleL2) :
    ∀ᵐ x : UnitAddCircle ∂volume, circleCharacter r u x = fourier r x*u x :=
  (circleCharacter_hasLp r u).coeFn_toLp

private theorem circleCharacter_coeff (r : ℤ) (u : LayeredCircleL2) (n : ℤ) :
    fourierCoeff (circleCharacter r u) n = fourierCoeff u (n-r) := by
  change (∫ x : UnitAddCircle, fourier (-n) x • circleCharacter r u x) =
    ∫ x : UnitAddCircle, fourier (-(n-r)) x • u x
  apply integral_congr_ae
  filter_upwards [circleCharacter_ae r u] with x hx
  rw [hx,smul_eq_mul,smul_eq_mul,← mul_assoc,← fourier_add,show -n+r = -(n-r) by omega]

private theorem circleCharacter_ne_zero {u : LayeredCircleL2} (hu : u ≠ 0) (r : ℤ) :
    circleCharacter r u ≠ 0 := by
  intro h
  apply hu
  apply (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  have he := circleCharacter_coeff r u (n+r)
  rw [add_sub_cancel_right,h,← fourierBasis_repr,map_zero,lp.coeFn_zero,Pi.zero_apply] at he
  simpa only [fourierBasis_repr,lp.coeFn_zero,Pi.zero_apply] using he.symm

private theorem circleCharacter_inner_move (r : ℤ) (v u : LayeredCircleL2) :
    inner ℂ v (circleCharacter r u) = inner ℂ (circleCharacter (-r) v) u := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circleCharacter_ae r u,circleCharacter_ae (-r) v] with x hu hv
  simp only [hu,hv,RCLike.inner_apply,fourier_neg,map_mul,Complex.conj_conj]
  ring

private theorem circleCharacter_potential_move (r : ℤ) (P : UnitAddCircle → ℝ) (hP : Continuous P)
    (v u : LayeredCircleL2) :
    inner ℂ v (layeredCirclePotential P hP (circleCharacter r u)) =
      inner ℂ (circleCharacter (-r) v) (layeredCirclePotential P hP u) := by
  let W := fun x : Cell => P (x 2)
  let hW := continuous_boundedPotential (hP.comp (continuous_apply 2))
  let L := paddedCircleValueLift 0
  have hLift (s : ℤ) (w : LayeredCircleL2) :
      L (circleCharacter s w) = characterL2Mul ![0,0,s] (L w) := by
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    dsimp only [L]
    rw [mFourierBasis_repr,mFourierBasis_repr,paddedCircleValueLift_coeff,characterL2Mul_coeff,
      paddedCircleValueLift_coeff]
    have h0 : (n-(![0,0,s] : Index)) 0 = n 0 := by
      change n 0-(0:ℤ) = n 0
      simp
    have h1 : (n-(![0,0,s] : Index)) 1 = n 1 := by
      change n 1-(0:ℤ) = n 1
      simp
    have h2 : (n-(![0,0,s] : Index)) 2 = n 2-s := rfl
    simp only [h0,h1,h2,circleCharacter_coeff]
  have hPadded (v u : LayeredCircleL2) :
      inner ℂ (L v) (potentialOperator W hW (L u)) = inner ℂ v (layeredCirclePotential P hP u) := by
    simpa only [L,paddedCircleValue_restrict_lift] using
      paddedCirclePotential_pairing 0 P hP (L v) (L u) (paddedCircleValueLift_support 0 u)
  rw [← hPadded,← hPadded,hLift,hLift,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potentialOperator_ae W hW (characterL2Mul ![0,0,r] (L u)),
    characterL2Mul_ae ![0,0,r] (L u),characterL2Mul_ae ![0,0,-r] (L v),
    potentialOperator_ae W hW (L u)]
      with x hPa hu hv hPb
  have hn : (![0,0,-r] : Index) = -(![0,0,r] : Index) := by
    funext j
    fin_cases j
    · change (0:ℤ) = -0
      simp
    · change (0:ℤ) = -0
      simp
    · rfl
  rw [hn] at hv
  simp only [hn]
  simp only [hPa,hu,hv,hPb,RCLike.inner_apply,mFourier_neg,map_mul,Complex.conj_conj]
  ring

private def circleGraphPhaseShift {β γ : ℝ} (r : ℤ) (hγ : γ = β-2*Real.pi*r)
    (u : ShiftedCircleGraph β) : ShiftedCircleGraph γ :=
  ⟨(circleCharacter r (shiftedCircleValue β u),circleCharacter r (shiftedCircleMomentum β u)),by
    apply (mem_shiftedCircleGraph_iff _ _).mpr
    intro n
    rw [circleCharacter_coeff,circleCharacter_coeff,shiftedCircleMomentum_coeff]
    congr 2
    simp only [Int.cast_sub,hγ]
    ring⟩

/-- An integral reciprocal shift of the last phase retains a normalized
circle eigenstate at the same energy and squared first momentum. -/
theorem shiftedCirclePresent_add_period
    {β : ℝ} (r : ℤ) {κ t E : ℝ} {V B : UnitAddCircle → ℝ}
    {hV : Continuous V} {hB : Continuous B}
    (h : ShiftedCirclePresent β κ t V B hV hB E) :
    ShiftedCirclePresent (β+2*Real.pi*r) κ t V B hV hB E := by
  let γ := β+2*Real.pi*r
  have hγ : γ = β-2*Real.pi*((-r:ℤ):ℝ) := by simp [γ]
  have hβ : β = γ-2*Real.pi*r := by simp [γ]
  obtain ⟨u,hu,hw⟩ := h
  refine ⟨circleGraphPhaseShift (-r) hγ u,?_,fun v => ?_⟩
  · have hu' : shiftedCircleValue β u ≠ 0 := by
      intro h0
      apply hu
      exact shiftedCircleValue_injective β (h0.trans (map_zero _).symm)
    intro h0
    have hv := congrArg (shiftedCircleValue γ) h0
    rw [map_zero] at hv
    exact circleCharacter_ne_zero hu' (-r) hv
  let v₀ := circleGraphPhaseShift r hβ v
  have he := hw v₀
  change shiftedCircleWeakForm κ t V B hV hB v₀ u =
    (E:ℂ)*inner ℂ (shiftedCircleValue β v₀) (shiftedCircleValue β u) at he
  unfold shiftedCircleWeakForm at he ⊢
  change (κ:ℂ)*inner ℂ (shiftedCircleMomentum γ v) (circleCharacter (-r) (shiftedCircleMomentum β u)) +
    inner ℂ (shiftedCircleValue γ v) (layeredCirclePotential V hV (circleCharacter (-r) (shiftedCircleValue β u))) +
    (t:ℂ)*inner ℂ (shiftedCircleValue γ v) (layeredCirclePotential B hB (circleCharacter (-r) (shiftedCircleValue β u))) =
      (E:ℂ)*inner ℂ (shiftedCircleValue γ v) (circleCharacter (-r) (shiftedCircleValue β u))
  rw [circleCharacter_inner_move,circleCharacter_potential_move,circleCharacter_potential_move,
    circleCharacter_inner_move]
  have hV0 : shiftedCircleValue β v₀ = circleCharacter r (shiftedCircleValue γ v) := rfl
  have hD0 : shiftedCircleMomentum β v₀ = circleCharacter r (shiftedCircleMomentum γ v) := rfl
  rw [hV0,hD0] at he
  simpa only [neg_neg] using he

end PeriodicAcoustic.Class45

