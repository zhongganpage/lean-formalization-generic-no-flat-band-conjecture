import PeriodicAcoustic.Class42HaarReferenceBounds
import PeriodicAcoustic.Class42UniformAxialAlgebra

/-! Common optical budgets for a family of transverse Haar references. -/

noncomputable section

open Function UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Powers of the Haar optical Jacobian reduce to powers of the Haar
reference and a scalar depending on the optical length. -/
theorem transverseHaarReference_opticalJacobian_rpow (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (hPos : ∀ t, 0 < transverseHaarReference α t) (s : ℝ) :
    let r := transverseHaarReference α
    let L := opticalLength r (fun _ => 1)
    let J := axialProfile (opticalJacobian r (fun _ => 1))
    (fun x => J x ^ s) = fun x => L ^ (-s) * axialProfile r x ^ (-s/2) := by
  let r := transverseHaarReference α
  let L := opticalLength r (fun _ => 1)
  let j := opticalJacobian r (fun _ => 1)
  let J := axialProfile j
  change (fun x => J x ^ s) = fun x => L ^ (-s) * axialProfile r x ^ (-s/2)
  have hr := transverseHaarReference_periodic α
  have hj := opticalJacobian_periodic r (fun _ => 1) hr (fun _ => rfl)
  have hL : 0 < L := opticalLength_pos r (fun _ => 1)
    (transverseHaarReference_smooth α hα).continuous continuous_const hPos (fun _ => zero_lt_one)
  funext x
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  change axialProfile j (torusProjection y) ^ s = L ^ (-s) * axialProfile r (torusProjection y) ^ (-s/2)
  rw [axialProfile_lift j hj,axialProfile_lift r hr]
  change (Real.sqrt (1/r (y 0))/L)^s = L^(-s)*r (y 0)^(-s/2)
  have hExponent : -((1/(2:ℝ))*s) = -s/2 := by ring
  rw [Real.div_rpow (Real.sqrt_nonneg _) hL.le,one_div,Real.sqrt_inv,
    Real.inv_rpow (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul (hPos _).le,
    ← Real.rpow_neg (hPos _).le,hExponent,div_eq_mul_inv,← Real.rpow_neg hL.le,mul_comm]

/-- The derivative cap for a fixed power of the forward Haar Jacobian. -/
def haarOpticalJacobianPowerBudget (a B : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  max ((Real.sqrt (1/B))^(-s)) ((Real.sqrt (1/a))^(-s)) *
    axialPositivePowerBudget a B N (-s/2)

theorem haarOpticalJacobianPowerBudget_nonneg {a B : ℝ} (ha : 0 ≤ a) (N : ℕ) (s : ℝ) :
    0 ≤ haarOpticalJacobianPowerBudget a B N s := by
  apply mul_nonneg ((Real.rpow_nonneg (Real.sqrt_nonneg _) _).trans (le_max_left _ _))
  cases N with
  | zero => exact (Real.rpow_nonneg ha _).trans (le_max_left _ _)
  | succ N => exact ((Real.rpow_nonneg ha _).trans (le_max_left _ _)).trans (le_max_left _ _)

/-- Common axial derivative caps for all fixed powers of the Haar
Jacobian, including the inverse Jacobian and half-density weight. -/
theorem transverseHaarReference_opticalJacobian_rpow_uniform {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α)
    (s : ℝ) :
    let J := axialProfile (opticalJacobian (transverseHaarReference α) (fun _ => 1))
    SmoothPeriodicScalar (fun x => ((J x ^ s : ℝ) : ℂ)) ∧
      AxialDerivativesBounded N (haarOpticalJacobianPowerBudget a B N s) (fun x => J x ^ s) := by
  let r := transverseHaarReference α
  let L := opticalLength r (fun _ => 1)
  let J := axialProfile (opticalJacobian r (fun _ => 1))
  have hr (t : ℝ) : a ≤ r t ∧ r t ≤ B := transverseHaarReference_bounds hα hFloor hBudget t
  have hrpos (t : ℝ) : 0 < r t := ha.trans_le (hr t).1
  have hB : 0 < B := (hrpos 0).trans_le (hr 0).2
  have hRefFloor (x : Cell) : a ≤ axialProfile r x := by
    unfold axialProfile
    exact (hr _).1
  have hRefSmooth : SmoothPeriodicScalar (fun x => (axialProfile r x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth r (transverseHaarReference_periodic α)
      (transverseHaarReference_smooth α hα))
  have hRef := axialDerivativesBounded_transverseHaarReference hα hBudget
  have hLength := transverseHaarReference_opticalLength_bounds hα ha hFloor hBudget
  have hL : 0 < L := (Real.sqrt_pos.mpr (one_div_pos.mpr hB)).trans_le hLength.1
  have hScale : L ^ (-s) ≤ max ((Real.sqrt (1/B))^(-s)) ((Real.sqrt (1/a))^(-s)) := by
    rcases le_total 0 (-s) with hs | hs
    · exact (Real.rpow_le_rpow hL.le hLength.2 hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (one_div_pos.mpr hB)) hLength.1 hs).trans
        (le_max_left _ _)
  have hPow := axialDerivativesBounded_rpow_uniform ha N (-s/2) (axialProfile r) hRefSmooth hRefFloor hRef
  have hPowNN : 0 ≤ axialPositivePowerBudget a B N (-s/2) :=
    (abs_nonneg _).trans (hPow 0 (Nat.zero_le _) 0)
  have hPowerSmooth := smoothPeriodicScalar_rpow_of_pos hRefSmooth
    (fun x => ha.trans_le (hRefFloor x)) (-s/2)
  change SmoothPeriodicScalar (fun x => ((J x ^ s : ℝ) : ℂ)) ∧
    AxialDerivativesBounded N (haarOpticalJacobianPowerBudget a B N s) (fun x => J x ^ s)
  have he : (fun x => J x ^ s) = fun x => L^(-s)*axialProfile r x^(-s/2) :=
    transverseHaarReference_opticalJacobian_rpow α hα hrpos s
  constructor
  · have heC : (fun x => ((J x ^ s : ℝ) : ℂ)) =
        fun x => ((L^(-s)*axialProfile r x^(-s/2) : ℝ) : ℂ) :=
      funext fun x => congrArg Complex.ofReal (congrFun he x)
    rw [heC]
    simp only [Complex.ofReal_mul]
    exact contDiff_const.mul hPowerSmooth
  · rw [he]
    have h := axialDerivativesBounded_realScale hPow (L^(-s))
    rw [abs_of_nonneg (Real.rpow_nonneg hL.le _)] at h
    exact fun k hk x => (h k hk x).trans (mul_le_mul_of_nonneg_right hScale hPowNN)

/-- A Jacobian power transported by the Haar optical chart has a cap
depending only on the reference bounds and the source budget. -/
def haarOpticalPullbackBudget (a B : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  axialWeightedPullbackBudget (haarOpticalJacobianPowerBudget a B N (-1)) N *
    haarOpticalJacobianPowerBudget a B N s

theorem haarOpticalPullbackBudget_nonneg {a B : ℝ} (ha : 0 ≤ a) (N : ℕ) (s : ℝ) :
    0 ≤ haarOpticalPullbackBudget a B N s := by
  apply mul_nonneg _ (haarOpticalJacobianPowerBudget_nonneg ha N s)
  cases N with
  | zero => exact zero_le_one
  | succ N => exact (zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)

theorem fixedAxialOptical_haarReference_weightedPullback_uniform
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α)
    (hPos : ∀ t, 0 < transverseHaarReference α t) (s : ℝ)
    {u : Cell → ℝ} (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    {U : ℝ} (hU : AxialDerivativesBounded N U u) :
    let r := transverseHaarReference α
    let D := fixedAxialOpticalDisplacement r (transverseHaarReference_smooth α hα)
      (transverseHaarReference_periodic α) hPos
    let J := axialProfile (opticalJacobian r (fun _ => 1))
    AxialDerivativesBounded N (haarOpticalPullbackBudget a B N s * U)
      (axialOpticalWeightedPullback D.ψ (fun x => J x ^ s) u) := by
  let r := transverseHaarReference α
  let hr := transverseHaarReference_smooth α hα
  let hper := transverseHaarReference_periodic α
  let D := fixedAxialOpticalDisplacement r hr hper hPos
  let j := opticalJacobian r (fun _ => 1)
  let J := axialProfile j
  have hjper := opticalJacobian_periodic r (fun _ => 1) hper (fun _ => rfl)
  have hjpos := opticalJacobian_pos r (fun _ => 1) hr.continuous continuous_const hPos (fun _ => zero_lt_one)
  have hJ := axialProfile_lift j hjper
  obtain ⟨hiS,hiB⟩ := transverseHaarReference_opticalJacobian_rpow_uniform hα ha hFloor hBudget (-1)
  obtain ⟨hwS,hwB⟩ := transverseHaarReference_opticalJacobian_rpow_uniform hα ha hFloor hBudget s
  simp only [Real.rpow_neg_one] at hiS hiB
  exact axialOpticalWeightedPullback_axialDerivativesBounded_uniform D hJ hjpos hiS N hiB
    (fun x => J x ^ s) u hwS hu hwB hU

private theorem axiallyBounded_one (N : ℕ) : AxialDerivativesBounded N 1 (fun _ => 1) := by
  intro k _ x
  cases k with
  | zero => simp
  | succ k =>
    have h : realCoordinateDeriv 0 (fun _ => 1) = 0 := funext (fun _ => deriv_const _ _)
    have h₀ : realCoordinateDeriv 0 (0 : Cell → ℝ) = 0 := funext (fun _ => deriv_const _ _)
    rw [Function.iterate_succ_apply,h,(Function.IsFixedPt.iterate h₀ k).eq]
    simp

/-- The actual transported half-density is smooth and has both a
positive common floor and a common axial derivative budget. -/
theorem fixedAxialOptical_haarReference_halfDensity_uniform
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α)
    (hPos : ∀ t, 0 < transverseHaarReference α t) :
    let r := transverseHaarReference α
    let D := fixedAxialOpticalDisplacement r (transverseHaarReference_smooth α hα)
      (transverseHaarReference_periodic α) hPos
    let J := axialProfile (opticalJacobian r (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    let m := Real.sqrt ((haarOpticalJacobianPowerBudget a B N 1+1)⁻¹)
    0 < m ∧ (∀ x, m ≤ f x) ∧ SmoothPeriodicScalar (fun x => (f x : ℂ)) ∧
      AxialDerivativesBounded N (haarOpticalPullbackBudget a B N (-(1/2))) f := by
  let r := transverseHaarReference α
  let hr := transverseHaarReference_smooth α hα
  let hper := transverseHaarReference_periodic α
  let D := fixedAxialOpticalDisplacement r hr hper hPos
  let j := opticalJacobian r (fun _ => 1)
  let J := axialProfile j
  let K := haarOpticalJacobianPowerBudget a B N 1
  let m := Real.sqrt ((K+1)⁻¹)
  have hjpos := opticalJacobian_pos r (fun _ => 1) hr.continuous continuous_const hPos (fun _ => zero_lt_one)
  have hJpos := axialProfile_positive j hjpos
  obtain ⟨_,hJB⟩ := transverseHaarReference_opticalJacobian_rpow_uniform hα ha hFloor hBudget 1
  have hJcap (x : Cell) : |J x| ≤ K := by
    simpa only [Real.rpow_one,Function.iterate_zero_apply] using hJB 0 (Nat.zero_le _) x
  have hKpos : 0 < K+1 := by linarith [(abs_nonneg (J 0)).trans (hJcap 0)]
  have hS : SmoothPeriodicScalar (fun x : Cell => (1:ℂ)) := contDiff_const
  obtain ⟨hwS,_⟩ := transverseHaarReference_opticalJacobian_rpow_uniform hα ha hFloor hBudget (-(1/2))
  have he : axialOpticalHalfDensity D.ψ J =
      axialOpticalWeightedPullback D.ψ (fun x => J x ^ (-(1/2):ℝ)) (fun _ => 1) := by
    funext x
    rw [axialOpticalHalfDensity,axialOpticalWeightedPullback,mul_one,Real.sqrt_eq_rpow,
      Real.rpow_neg_eq_inv_rpow]
  change 0 < m ∧ (∀ x, m ≤ axialOpticalHalfDensity D.ψ J x) ∧
    SmoothPeriodicScalar (fun x => (axialOpticalHalfDensity D.ψ J x : ℂ)) ∧
    AxialDerivativesBounded N (haarOpticalPullbackBudget a B N (-(1/2))) (axialOpticalHalfDensity D.ψ J)
  refine ⟨Real.sqrt_pos.mpr (inv_pos.mpr hKpos),fun x => ?_,?_⟩
  · rw [axialOpticalHalfDensity]
    apply Real.sqrt_le_sqrt
    exact (inv_le_inv₀ hKpos (hJpos _)).mpr
      ((le_abs_self _).trans ((hJcap _).trans (le_add_of_nonneg_right zero_le_one)))
  · rw [he]
    refine ⟨axialOpticalWeightedPullback_smooth _ D.smooth_inverse _ _ hwS hS,?_⟩
    simpa only [mul_one] using fixedAxialOptical_haarReference_weightedPullback_uniform
      hα ha hFloor hBudget hPos (-(1/2)) hS (axiallyBounded_one N)

/-- A transported principal coefficient or coefficient difference has a
uniform axial budget derived from the original profile budget. -/
theorem fixedAxialOptical_haarReference_transportedProfile_uniform
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α)
    (hPos : ∀ t, 0 < transverseHaarReference α t)
    {u : Cell → ℝ} (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
    {U : ℝ} (hU : AxialDerivativesBounded N U u) :
    let r := transverseHaarReference α
    let D := fixedAxialOpticalDisplacement r (transverseHaarReference_smooth α hα)
      (transverseHaarReference_periodic α) hPos
    let J := axialProfile (opticalJacobian r (fun _ => 1))
    AxialDerivativesBounded N (haarOpticalPullbackBudget a B N 2 * U)
      (axialOpticalTransportedProfile D.ψ J u) := by
  let r := transverseHaarReference α
  let D := fixedAxialOpticalDisplacement r (transverseHaarReference_smooth α hα)
    (transverseHaarReference_periodic α) hPos
  let J := axialProfile (opticalJacobian r (fun _ => 1))
  change AxialDerivativesBounded N (haarOpticalPullbackBudget a B N 2 * U)
    (axialOpticalWeightedPullback D.ψ (fun x => (J x)^(2:ℕ)) u)
  have h := fixedAxialOptical_haarReference_weightedPullback_uniform hα ha hFloor hBudget hPos 2 hu hU
  change AxialDerivativesBounded N (haarOpticalPullbackBudget a B N 2 * U)
    (axialOpticalWeightedPullback D.ψ (fun x => (J x)^(2:ℝ)) u) at h
  simpa only [Real.rpow_two] using h

/-- The original positive floor gives an explicit common floor for the
physical principal coefficient after the Haar optical change. -/
theorem fixedAxialOptical_haarReference_transportedProfile_floor
    {α : Cell → ℝ} (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) {a B : ℝ} {N : ℕ}
    (ha : 0 < a) (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded N B α)
    (hPos : ∀ t, 0 < transverseHaarReference α t) :
    let r := transverseHaarReference α
    let D := fixedAxialOpticalDisplacement r (transverseHaarReference_smooth α hα)
      (transverseHaarReference_periodic α) hPos
    let J := axialProfile (opticalJacobian r (fun _ => 1))
    ∀ x, a^2/B ≤ axialOpticalTransportedProfile D.ψ J α x := by
  let r := transverseHaarReference α
  let hr := transverseHaarReference_smooth α hα
  let hper := transverseHaarReference_periodic α
  let D := fixedAxialOpticalDisplacement r hr hper hPos
  let j := opticalJacobian r (fun _ => 1)
  let J := axialProfile j
  let κ := 1/(opticalLength r (fun _ => 1))^2
  have hκ : a ≤ κ := (transverseHaarReference_opticalStrength_bounds hα ha hFloor hBudget).1
  have hJ (x : Cell) : J x^2 = κ / axialProfile r x := by
    unfold J j κ axialProfile opticalJacobian
    rw [div_pow,Real.sq_sqrt (one_div_nonneg.mpr (hPos _).le)]
    ring
  have hJbound (x : Cell) : a/B ≤ J x^2 := by
    rw [hJ]
    have hRx : 0 < axialProfile r x := by unfold axialProfile; exact hPos _
    have hRMax : axialProfile r x ≤ B := by
      unfold axialProfile
      exact (transverseHaarReference_bounds hα hFloor hBudget _).2
    exact (div_le_div_of_nonneg_left ha.le hRx hRMax).trans (div_le_div_of_nonneg_right hκ hRx.le)
  change ∀ x : Cell, a^2/B ≤ axialOpticalTransportedProfile D.ψ J α x
  intro x
  rw [axialOpticalTransportedProfile]
  calc
    a^2/B = (a/B)*a := by ring
    _ ≤ _ := mul_le_mul (hJbound _) (hFloor _) ha.le (sq_nonneg _)

end PeriodicAcoustic.Class42
