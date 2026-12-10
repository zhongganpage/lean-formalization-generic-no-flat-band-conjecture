import PeriodicAcoustic.Class41PhysicalCutCircleUpper
import PeriodicAcoustic.Class41ShiftedCircleTrialCount

/-! A single nodal cut bounds the number of circle trial modes by a
uniform square-root count in the cutoff energy. -/

noncomputable section

open MeasureTheory Set UnitAddTorus Module
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class37 Class41

attribute [local instance] circleHaarMeasureSpace

private theorem shiftedCircleQuadratic_combinePotential
    {β κ t : ℝ} (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (u : ShiftedCircleGraph β) :
    shiftedCircleQuadratic κ t V B hV hB u =
      shiftedCircleQuadratic κ 0 (fun z => V z+t*B z) 0
        (hV.add (continuous_const.mul hB)) continuous_const u := by
  rw [shiftedCircleQuadratic_eq_kinetic_add_integral,shiftedCircleQuadratic_eq_kinetic_add_integral]
  simp only [zero_mul,add_zero]

/-- One cut of the circle costs at most one trial direction. The
remaining upper count is bounded by the exact periodic Fourier count
above the lower potential bound. -/
theorem closedTrialCount_shiftedCircle_le_cutCircleModes
    {β κ t E a : ℝ} (hκ : 0 < κ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hFloor : ∀ z, a ≤ V z + t*B z) :
    closedTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass E ≤
      (cutCircleModes (1/(2*Real.pi*Real.sqrt κ)) (E-a)).card + 1 := by
  let P (z : UnitAddCircle) := V z+t*B z
  let hP : Continuous P := hV.add (continuous_const.mul hB)
  have hEq : closedTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass E =
      closedTrialCount (shiftedCircleQuadratic (β := β) κ 0 P 0 hP continuous_const) shiftedCircleMass E := by
    simp only [closedTrialCount,shiftedCircleQuadratic_combinePotential V B hV hB,P]
  rw [hEq]
  unfold closedTrialCount
  apply trialCount_le_of_forall_finrank_le
  intro U hU hTrial
  let _ : FiniteDimensional ℂ U := hU
  obtain ⟨cut,hCut,observe,hInj⟩ := shiftedCircle_exists_upper_cut_observe
    hκ P hP (J := 1) (by decide) (fun _ => a) (fun _ z _ => hFloor (z : UnitAddCircle)) U hTrial
  have hObserve := LinearMap.finrank_le_finrank_of_injective hInj
  rw [cutCircleCoefficientSpace_finrank] at hObserve
  exact hCut.trans (Nat.add_le_add_right (by simpa using hObserve) 1)

/-- For a potential with nonnegative quadratic momentum dependence,
the upper trial count grows at most as the square root of the energy,
uniformly in both momentum and phase. -/
theorem strictTrialCount_shiftedCircle_le_sqrt
    {β κ q E a : ℝ} (hκ : 0 < κ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVmin : ∀ z, a ≤ V z) (hB0 : ∀ z, 0 ≤ B z) :
    (strictTrialCount (shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB)
      shiftedCircleMass E : ℝ) ≤ 2*(1/(2*Real.pi*Real.sqrt κ))*Real.sqrt (E-a)+2 := by
  let Q := shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB
  have hStrict : strictTrialCount Q shiftedCircleMass E ≤ closedTrialCount Q shiftedCircleMass E :=
    trialCount_mono (bddAbove_shiftedCircle_closedTrialDimensions hκ (q^2) E V B hV hB)
      (fun _ _ h => h.le)
  have hCard := hStrict.trans (closedTrialCount_shiftedCircle_le_cutCircleModes hκ V B hV hB
    (fun z => (hVmin z).trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg q) (hB0 z)))))
  have hCard' : (strictTrialCount Q shiftedCircleMass E : ℝ) ≤
      ((cutCircleModes (1/(2*Real.pi*Real.sqrt κ)) (E-a)).card : ℝ) + 1 := by
    exact_mod_cast hCard
  have hFree := (cutCircleModes_card_bounds (show 0 ≤ 1/(2*Real.pi*Real.sqrt κ) by positivity) (E-a)).2
  linarith only [hCard',hFree]

/-- A cutoff affine in the nonnegative energy has a uniform trial count
bound proportional to `√(E+1)`, also at the bottom of the spectrum. -/
theorem exists_uniform_shiftedCircle_upperCount_le_sqrtEnergy
    {κ u v a : ℝ} (hκ : 0 < κ) (hu : 0 ≤ u)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hVmin : ∀ z, a ≤ V z) (hB0 : ∀ z, 0 ≤ B z) :
    ∃ M ≥ 0, ∀ E ≥ 0, ∀ q β : ℝ,
      (strictTrialCount (shiftedCircleQuadratic (β := β) κ (q^2) V B hV hB)
        shiftedCircleMass (u*E+v) : ℝ) ≤ M*Real.sqrt (E+1) := by
  let D := u+|v-a|+1
  let k := 1/(2*Real.pi*Real.sqrt κ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  refine ⟨2+2*k*Real.sqrt D,by positivity,?_⟩
  intro E hE q β
  have hDu : u ≤ D := by dsimp only [D]; linarith only [abs_nonneg (v-a)]
  have hDv : v-a ≤ D := by dsimp only [D]; linarith only [le_abs_self (v-a),hu]
  have hEnergy : u*E+v-a ≤ D*(E+1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hDu hE,hDv]
  have hRoot : Real.sqrt (u*E+v-a) ≤ Real.sqrt D*Real.sqrt (E+1) := by
    rw [← Real.sqrt_mul hD]
    exact Real.sqrt_le_sqrt hEnergy
  have hLarge : 1 ≤ Real.sqrt (E+1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ E+1 by linarith only [hE])
  calc
    _ ≤ 2*k*Real.sqrt (u*E+v-a)+2 :=
      strictTrialCount_shiftedCircle_le_sqrt hκ V B hV hB hVmin hB0
    _ ≤ 2*k*(Real.sqrt D*Real.sqrt (E+1))+2 :=
      add_le_add (mul_le_mul_of_nonneg_left hRoot (show 0 ≤ 2*k by positivity)) le_rfl
    _ = (2*k*Real.sqrt D)*Real.sqrt (E+1)+2 := by ring
    _ ≤ _ := by rw [add_mul]; linarith only [hLarge]

/-- There are no strict trials below the lower bound for the potential.
In particular the shell rank has bounded support in first momentum. -/
theorem strictTrialCount_shiftedCircle_eq_zero_of_floor
    {β κ t E : ℝ} (hκ : 0 ≤ κ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (hFloor : ∀ z, E ≤ V z+t*B z) :
    strictTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass E = 0 := by
  let P (z : UnitAddCircle) := V z+t*B z
  let hP : Continuous P := hV.add (continuous_const.mul hB)
  have hEq : strictTrialCount (shiftedCircleQuadratic (β := β) κ t V B hV hB) shiftedCircleMass E =
      strictTrialCount (shiftedCircleQuadratic (β := β) κ 0 P 0 hP continuous_const) shiftedCircleMass E := by
    simp only [strictTrialCount,shiftedCircleQuadratic_combinePotential V B hV hB,P]
  rw [hEq]
  apply Nat.eq_zero_of_le_zero
  unfold strictTrialCount
  apply trialCount_le_of_forall_finrank_le
  intro U _ hU
  have hBot : U = ⊥ := by
    apply (U.eq_bot_iff).mpr
    intro u hu
    by_contra hn
    let f := shiftedCircleValue β u
    let Pmax : C(UnitAddCircle,ℝ) := ⟨P,hP⟩
    have hUpper (z : UnitAddCircle) : P z ≤ ‖Pmax‖ :=
      (le_abs_self _).trans (Pmax.norm_coe_le_norm z)
    have hlow := (layeredCirclePotential_inner_bounds P hP hFloor hUpper f).1
    have hK := mul_nonneg hκ (sq_nonneg ‖shiftedCircleMomentum β u‖)
    have hTrial := hU u hu hn
    simp only [shiftedCircleQuadratic, shiftedCircleWeakForm, shiftedCircleMass,
      Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_zero, zero_mul, add_zero] at hTrial
    rw [show (inner ℂ (shiftedCircleMomentum β u) (shiftedCircleMomentum β u)).re =
      ‖shiftedCircleMomentum β u‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm] at hTrial
    linarith only [hTrial,hlow,hK]
  simp [hBot]

end PeriodicAcoustic.Class44
