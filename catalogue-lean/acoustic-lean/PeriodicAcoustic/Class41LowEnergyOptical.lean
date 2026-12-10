import PeriodicAcoustic.Class39OpticalCoordinate
import PeriodicAcoustic.Class41LayeredChannelOptical
import PeriodicAcoustic.Class41ShiftedCircleGraph
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A fixed axial optical chart reduces every low-energy channel to one
constant-kinetic circle pencil. Its two potentials are independent of both
the energy and the channel parameter. -/

noncomputable section

open Filter Function MeasureTheory UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43

/-- The fixed chart uses unit reference speed. -/
def layeredLowOpticalChart (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) :
    AxialOpticalChart (opticalJacobian F (fun _ => 1)) :=
  axialOpticalChart F (fun _ => 1) hF contDiff_const hFpos (fun _ => zero_lt_one)
    hFper (fun _ => rfl)

/-- Multiplying the energy by this positive factor sets the kinetic
coefficient to one. -/
def layeredLowOpticalScale (F : ℝ → ℝ) : ℝ :=
  opticalLength F (fun _ => 1)^2

theorem layeredLowOpticalScale_pos (F : ℝ → ℝ) (hF : Continuous F)
    (hFpos : ∀ z, 0 < F z) : 0 < layeredLowOpticalScale F :=
  sq_pos_of_pos (opticalLength_pos F _ hF continuous_const hFpos (fun _ => zero_lt_one))

/-- Evaluation of a real periodic profile on the circle. -/
def circleProfile (W : ℝ → ℝ) (s : UnitAddCircle) : ℝ :=
  axialProfile W ![s,0,0]

theorem circleProfile_lift (W : ℝ → ℝ) (hW : Periodic W 1) (s : ℝ) :
    circleProfile W (s : UnitAddCircle) = W s := by
  have h : (![↑s,0,0] : Cell) = torusProjection ![s,0,0] := by
    funext i
    fin_cases i <;> simp [torusProjection]
  rw [circleProfile,h,axialProfile_lift W hW]
  rfl

theorem circleProfile_continuous (W : ℝ → ℝ) (hWper : Periodic W 1)
    (hW : ContDiff ℝ ∞ W) : Continuous (circleProfile W) :=
  (torusProjection_quotient.continuous_iff.mpr (axialProfile_smooth W hWper hW).continuous).comp
    (continuous_pi (fun i => by
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const))

theorem axialProfile_eq_circleProfile (W : ℝ → ℝ) (hW : Periodic W 1) (x : Cell) :
    axialProfile W x = circleProfile W (x 0) := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  exact (axialProfile_lift W hW y).trans (circleProfile_lift W hW (y 0)).symm

private theorem chart_inverse_periodic {J : ℝ → ℝ} (chart : AxialOpticalChart J) (z : ℝ) :
    chart.map.symm (z+1) = chart.map.symm z+1 := by
  simpa only [Int.cast_one] using chart.inverse_add_int z 1

private theorem periodic_derivative {u : ℝ → ℝ} (hu : Periodic u 1) :
    Periodic (deriv u) 1 := fun z => by
  rw [← deriv_comp_add_const]
  congr 1
  exact funext hu

/-- Real lift of the fixed-chart lower-order profiles. The scale is
included in the transverse profile, since the kinetic part is normalized. -/
def layeredLowTransportedB (F B : ℝ → ℝ) {J : ℝ → ℝ} (chart : AxialOpticalChart J) (z : ℝ) : ℝ :=
  layeredLowOpticalScale F * B (chart.map.symm z)

theorem layeredLowTransportedB_periodic (F B : ℝ → ℝ)
    {J : ℝ → ℝ} (chart : AxialOpticalChart J) (hB : Periodic B 1) :
    Periodic (layeredLowTransportedB F B chart) 1 := fun z => by
  unfold layeredLowTransportedB
  rw [chart_inverse_periodic chart,hB (chart.map.symm z)]

theorem layeredLowTransportedB_smooth (F B : ℝ → ℝ)
    {J : ℝ → ℝ} (chart : AxialOpticalChart J) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (layeredLowTransportedB F B chart) :=
  contDiff_const.mul (hB.comp chart.inverse_smooth)

theorem layeredEnergyDensityCorrection_periodic (F : ℝ → ℝ)
    {J : ℝ → ℝ} (chart : AxialOpticalChart J) (hF : Periodic F 1) (hJ : Periodic J 1) :
    Periodic (layeredEnergyDensityCorrection F chart) 1 := by
  have hg : Periodic (layeredEnergyDensity F chart) 1 := fun z => by
    unfold layeredEnergyDensity
    rw [chart_inverse_periodic chart,hF (chart.map.symm z),hJ (chart.map.symm z)]
  intro z
  unfold layeredEnergyDensityCorrection
  rw [(periodic_derivative (periodic_derivative hg)) z,hg z]

theorem layeredEnergyDensityCorrection_smooth (F : ℝ → ℝ)
    {J : ℝ → ℝ} (chart : AxialOpticalChart J) (hF : ContDiff ℝ ∞ F)
    (hJ : ContDiff ℝ ∞ J) (hFpos : ∀ z, 0 < F z) (hJpos : ∀ z, 0 < J z) :
    ContDiff ℝ ∞ (layeredEnergyDensityCorrection F chart) := by
  have hgpos (z : ℝ) : 0 < layeredEnergyDensity F chart z :=
    Real.sqrt_pos.mpr (mul_pos (hFpos _) (hJpos _))
  have hg : ContDiff ℝ ∞ (layeredEnergyDensity F chart) :=
    ((hF.comp chart.inverse_smooth).mul (hJ.comp chart.inverse_smooth)).sqrt
      (fun _ => (mul_pos (hFpos _) (hJpos _)).ne')
  exact ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hg).2).2).div hg
    (fun z => (hgpos z).ne')

/-- Exact fixed-chart normalization of the padded axial weak operator.
The potential is the affine pencil (W+q^2\widetilde B), and the phase is retained. -/
theorem layeredLow_rankOne_present_normalized
    (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Periodic F 1) (hBper : Periodic B 1)
    (hFpos : ∀ z, 0 < F z) (q l : ℝ)
    (hV : BoundedPotential (axialProfile (fun z => q^2*B z))) :
    let chart := layeredLowOpticalChart F hF hFper hFpos
    let W := circleProfile (layeredEnergyDensityCorrection F chart)
    let B' := circleProfile (layeredLowTransportedB F B chart)
    let Q := fun x : Cell => W (x 0) + q^2*B' (x 0)
    ∃ hQ : BoundedPotential Q, ∀ k : Phase,
      PresentWithPotential (rankOneAxialField (axialProfile F)) (potentialOperator _ hV) k l ↔
      PresentWithPotential (rankOneAxialField 1) (potentialOperator Q hQ) k
        (layeredLowOpticalScale F*l) := by
  let c : ℝ → ℝ := fun _ => 1
  let j := opticalJacobian F c
  let J := axialProfile j
  let chart := layeredLowOpticalChart F hF hFper hFpos
  let S := layeredLowOpticalScale F
  let D := fixedAxialOpticalDisplacement F hF hFper hFpos
  let α := axialProfile F
  let V := axialProfile (fun z => q^2*B z)
  let a := axialOpticalTransportedProfile D.ψ J α
  let f := rankOneOpticalDensity D.ψ J α
  let Wr := layeredEnergyDensityCorrection F chart
  let Br := layeredLowTransportedB F B chart
  let Q := fun x : Cell => circleProfile Wr (x 0) + q^2*circleProfile Br (x 0)
  have hS : 0 < S := layeredLowOpticalScale_pos F hF.continuous hFpos
  have hjper : Periodic j 1 := opticalJacobian_periodic F c hFper (fun _ => rfl)
  have hjpos := opticalJacobian_pos F c hF.continuous continuous_const hFpos (fun _=>zero_lt_one)
  have hjs := opticalJacobian_smooth F c hF contDiff_const hFpos (fun _=>zero_lt_one)
  have hB'per : Periodic (fun z => q^2*B z) 1 := fun z => by
    change q^2*B (z+1) = q^2*B z
    rw [hBper z]
  have hVs := axialProfile_smooth _ hB'per (contDiff_const.mul hB)
  have hV' := continuous_boundedPotential
    ((torusProjection_quotient.continuous_iff.mpr hVs.continuous).comp D.smooth_inverse.map_continuous)
  have hWrper : Periodic Wr 1 := layeredEnergyDensityCorrection_periodic F chart hFper hjper
  have hBrper : Periodic Br 1 := layeredLowTransportedB_periodic F B chart hBper
  have hWrs : ContDiff ℝ ∞ Wr := layeredEnergyDensityCorrection_smooth F chart hF hjs hFpos hjpos
  have hBrs : ContDiff ℝ ∞ Br := layeredLowTransportedB_smooth F B chart hB
  have hQ : BoundedPotential Q := continuous_boundedPotential
    (((circleProfile_continuous Wr hWrper hWrs).comp (continuous_apply 0)).add
      (continuous_const.mul ((circleProfile_continuous Br hBrper hBrs).comp (continuous_apply 0))))
  obtain ⟨hf,hfpos,hEq⟩ := rankOneOpticalDensity_properties D α (axialProfile_smooth j hjper hjs)
    (axialProfile_smooth F hFper hF) (axialProfile_positive j hjpos) (axialProfile_positive F hFpos)
  have ha : a = fun _ => (1/S : ℝ) :=
    axialOpticalTransportedProfile_reference F hFper hFpos D.ψ
  obtain ⟨P,hTransport,hSymbol⟩ :=
    axialOptical_rankOne_present_iff_congruence_symbol D α V f hV hV' hf hfpos
      (fun x => by change 0 < a x; rw [ha]; exact one_div_pos.mpr hS) hEq l
  have hVlift (y : Phase) : V (displacementMap D.ψ (torusProjection y)) =
      q^2*B (chart.map.symm (y 0)) := by
    unfold V
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift _ hB'per]
    rfl
  have hflift (y : Phase) : f (torusProjection y) = layeredEnergyDensity F chart (y 0) := by
    unfold f rankOneOpticalDensity J α
    rw [← displacementLift_descends,D.inverse_lift,axialProfile_lift j hjper,axialProfile_lift F hFper]
    exact congrArg Real.sqrt (mul_comm _ _)
  let e := S*l
  have hP : P+(e : ℂ) • (1 : CellL2 →L[ℂ] CellL2) = potentialOperator Q hQ := by
    ext u : 1
    apply Lp.ext
    have hSc : ((e : ℂ) • (1 : CellL2 →L[ℂ] CellL2)) u = (e : ℂ) • u := by
      simp only [smul_apply,one_apply_eq_self]
    filter_upwards [hSymbol u,Lp.coeFn_add (P u) ((e : ℂ) • u),Lp.coeFn_smul (e : ℂ) u,
      potentialOperator_ae Q hQ u] with x hx hadd hsmul hQae
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    change P u (torusProjection y) =
      ((axialDensityCorrection 1 f (torusProjection y) : ℂ)
        + ((V (displacementMap D.ψ (torusProjection y)) : ℂ)-l)/(a (torusProjection y) : ℂ))*
        u (torusProjection y) at hx
    simp only [add_apply,hSc]
    change (P u+(e : ℂ) • u) (torusProjection y) =
      P u (torusProjection y)+((e : ℂ) • u) (torusProjection y) at hadd
    rw [hadd,hQae,hx,hsmul,axialDensityCorrection_unit_lift f _ hflift,hVlift,ha]
    change _ = ((circleProfile Wr (↑(y 0)) + q^2*circleProfile Br (↑(y 0)) : ℝ) : ℂ)*_
    rw [circleProfile_lift Wr hWrper,circleProfile_lift Br hBrper]
    simp only [Pi.smul_apply,smul_eq_mul,layeredLowTransportedB,Wr,Br,
      layeredEnergyDensityCorrection,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_div,Complex.ofReal_one,e]
    field_simp [show (S : ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hS.ne',
      show (layeredEnergyDensity F chart (y 0) : ℂ) ≠ 0 from
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (hFpos _) (hjpos _))).ne']
    dsimp only [S]
    ring
  refine ⟨hQ,fun k => (hTransport k).trans ?_⟩
  have hShift := presentWithPotential_shift_iff (rankOneAxialField 1) P k 0 e
  rw [zero_add,hP] at hShift
  exact hShift.symm


attribute [local instance] circleHaarMeasureSpace

private theorem circleInner_eq_tsum (f g : LayeredCircleL2) :
    inner ℂ f g = ∑' n, conj (fourierCoeff f n) * fourierCoeff g n := by
  let e := (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr
  rw [← e.inner_map_map, lp.inner_eq_tsum]
  simp only [e, fourierBasis_repr, RCLike.inner_apply, mul_comm]

private theorem layeredCirclePotential_affine (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) (t : ℝ) (f : LayeredCircleL2) :
    layeredCirclePotential (fun z => V z + t * B z) (hV.add (continuous_const.mul hB)) f =
      layeredCirclePotential V hV f + (t : ℂ) • layeredCirclePotential B hB f := by
  let V₃ (x : Cell) := V (x 2)
  let B₃ (x : Cell) := B (x 2)
  let Q₃ (x : Cell) := V₃ x + t * B₃ x
  have hV₃ : BoundedPotential V₃ := continuous_boundedPotential (hV.comp (continuous_apply 2))
  have hB₃ : BoundedPotential B₃ := continuous_boundedPotential (hB.comp (continuous_apply 2))
  have hQ₃ : BoundedPotential Q₃ := continuous_boundedPotential
    ((hV.add (continuous_const.mul hB)).comp (continuous_apply 2))
  have hOp : potentialOperator Q₃ hQ₃ =
      potentialOperator V₃ hV₃ + (t : ℂ) • potentialOperator B₃ hB₃ := by
    ext1 u
    apply Lp.ext
    let v := potentialOperator V₃ hV₃ u
    let b := potentialOperator B₃ hB₃ u
    filter_upwards [potentialOperator_ae Q₃ hQ₃ u, potentialOperator_ae V₃ hV₃ u,
      potentialOperator_ae B₃ hB₃ u, Lp.coeFn_add v ((t : ℂ) • b),
      Lp.coeFn_smul (t : ℂ) b] with x hq hv hb hadd hsmul
    change _ = (v + (t : ℂ) • b) x
    change (v + (t : ℂ) • b) x = v x + ((t : ℂ) • b) x at hadd
    change ((t : ℂ) • b) x = (t : ℂ) * b x at hsmul
    rw [hq, hadd, hsmul, show v x = _ from hv, show b x = _ from hb]
    simp only [Q₃, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  unfold layeredCirclePotential
  erw [hOp]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul]
  rfl

private theorem rankOneLast_mode_test (k : Phase) (n : Index) (u : FormVector k) :
    weakForm (rankOneLastField 1) (modeVector k n) u =
      ((momentum k n 2)^2 : ℂ) * inner ℂ (modeVector k n).val u.val := by
  let A (i j : Fin 3) : ℝ := if i = 2 ∧ j = 2 then 1 else 0
  have hA (i j : Fin 3) : A i j = A j i := by simp only [A, and_comm]
  have hField : (constantTensor A hA).field = rankOneLastField 1 := by
    funext x i j
    rw [constantTensor_field]
    rfl
  rw [← hField, constantTensor_mode_test]
  simp [constantModeEnergy, A, Fin.sum_univ_three, pow_two]

/-- A present normalized padded axial fibre supplies a nonzero solution
of the affine circle pencil at the same axial phase. -/
theorem rankOneAxial_present_shiftedCircle
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    (t e : ℝ) (k : Phase)
    (hQ : BoundedPotential (fun x : Cell => V (x 0) + t * B (x 0)))
    (hp : PresentWithPotential (rankOneAxialField 1) (potentialOperator _ hQ) k e) :
    ∃ u : ShiftedCircleGraph (k 0), u ≠ 0 ∧ ∀ v : ShiftedCircleGraph (k 0),
      shiftedCircleWeakForm 1 t V B hV hB v u =
        (e : ℂ) * inner ℂ (shiftedCircleValue (k 0) v) (shiftedCircleValue (k 0) u) := by
  let Q (z : UnitAddCircle) := V z + t * B z
  let hQc : Continuous Q := hV.add (continuous_const.mul hB)
  let k' := swapAxialLast k
  have hk' : k' 2 = k 0 := swapAxialLast_two k
  have hSwapQ : ((fun x : Cell => Q (x 0)) ∘ swapAxialLast) = fun x : Cell => Q (x 2) := by
    funext x
    simp only [Function.comp_apply, swapAxialLast_zero]
  let hQl : BoundedPotential (fun x : Cell => Q (x 2)) :=
    continuous_boundedPotential (hQc.comp (continuous_apply 2))
  have hQt : BoundedPotential ((fun x : Cell => Q (x 0)) ∘ swapAxialLast) := hSwapQ.symm ▸ hQl
  have hSwap := presentWithPotential_swapAxialLast (rankOneAxialField 1)
    (fun x : Cell => Q (x 0)) hQ hQt k e hp
  have hLast : PresentWithPotential (rankOneLastField 1) (potentialOperator _ hQl) k' e := by
    have hOp {P R : Cell → ℝ} (hP : BoundedPotential P) (hR : BoundedPotential R)
        (h : P = R) : potentialOperator P hP = potentialOperator R hR := by subst R; rfl
    rw [hOp hQt hQl hSwapQ] at hSwap
    convert hSwap using 2
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨U, hU, hEq⟩ := hLast
  obtain ⟨n, hn⟩ : ∃ n : Index, mFourierCoeff U.val n ≠ 0 := by
    by_contra! h
    apply hU
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp [mFourierBasis_repr, h n]
  let R := layeredChannelRestriction (n 0) (n 1) 0
  let f := R U.val
  let g := R (U.grad 2)
  have hR (X : CellL2) (j : ℤ) :
      fourierCoeff (R X) j = mFourierCoeff X (![n 0,n 1,j] : Index) := by
    rw [← fourierBasis_repr]
    simpa only [R, zero_add] using layeredChannelRestriction_coeff (n 0) (n 1) 0 j X
  have hmp (j : ℤ) : momentum k' (![n 0,n 1,j] : Index) 2 =
      2 * Real.pi * (j : ℝ) + k 0 := by
    rw [momentum, hk']
    rfl
  let u : ShiftedCircleGraph (k 0) := ⟨(f,g), (mem_shiftedCircleGraph_iff f g).mpr fun j => by
    rw [show fourierCoeff g j = _ from hR _ _, show fourierCoeff f j = _ from hR _ _,
      U.grad_coeff, hmp]⟩
  have hf : f ≠ 0 := by
    intro hz
    have h := hR U.val (n 2)
    rw [show R U.val = f from rfl, hz] at h
    have hIndex : (![n 0,n 1,n 2] : Index) = n := by
      funext i
      fin_cases i <;> rfl
    rw [hIndex] at h
    apply hn
    have hzero : fourierCoeff (0 : LayeredCircleL2) (n 2) = 0 := by
      rw [← fourierBasis_repr]
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply]
    exact h.symm.trans hzero
  refine ⟨u, fun hz => hf ?_, fun v => ?_⟩
  · have hzVal := congrArg (shiftedCircleValue (k 0)) hz
    rw [map_zero, show shiftedCircleValue (k 0) u = f from rfl] at hzVal
    exact hzVal
  · let P := layeredCirclePotential Q hQc
    let w := (e : ℂ) • f - P f
    have hPw : R (potentialOperator _ hQl U.val) = P f :=
      layeredChannelRestriction_potential Q hQc (n 0) (n 1) 0 U.val
    have hRow (j : ℤ) : ((2 * Real.pi * (j : ℝ) + k 0 : ℝ) : ℂ) *
        fourierCoeff g j = fourierCoeff w j := by
      let m : Index := ![n 0,n 1,j]
      have hmode := hEq (modeVector k' m)
      rw [rankOneLast_mode_test] at hmode
      change ((momentum k' m 2)^2 : ℂ) * inner ℂ (mFourierBasis m) U.val +
        inner ℂ (mFourierBasis m) (potentialOperator _ hQl U.val) =
        (e : ℂ) * inner ℂ (mFourierBasis m) U.val at hmode
      simp only [← HilbertBasis.repr_apply_apply, mFourierBasis_repr] at hmode
      have hWj : fourierCoeff w j = (e : ℂ) * fourierCoeff f j - fourierCoeff (P f) j := by
        rw [show w = (e : ℂ) • f - P f from rfl, ← fourierBasis_repr, map_sub, map_smul,
          lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          fourierBasis_repr, fourierBasis_repr]
      rw [hWj, ← hPw, show fourierCoeff g j = _ from hR _ _, U.grad_coeff, ← hmp j,
        show fourierCoeff f j = _ from hR _ _, hR]
      linear_combination hmode
    have hKin : inner ℂ (shiftedCircleMomentum (k 0) v) g =
        inner ℂ (shiftedCircleValue (k 0) v) w := by
      rw [circleInner_eq_tsum, circleInner_eq_tsum]
      apply tsum_congr
      intro j
      simp only [shiftedCircleMomentum_coeff, map_mul, Complex.conj_ofReal]
      rw [mul_comm ((2 * Real.pi * (j : ℝ) + k 0 : ℝ) : ℂ), mul_assoc, hRow]
    change (↑(1 : ℝ) : ℂ) * inner ℂ (shiftedCircleMomentum (k 0) v) g +
      inner ℂ (shiftedCircleValue (k 0) v) (layeredCirclePotential V hV f) +
      (t : ℂ) * inner ℂ (shiftedCircleValue (k 0) v) (layeredCirclePotential B hB f) =
      (e : ℂ) * inner ℂ (shiftedCircleValue (k 0) v) f
    rw [Complex.ofReal_one, one_mul, hKin]
    dsimp only [w, P, Q, hQc]
    rw [layeredCirclePotential_affine V B hV hB t f, inner_sub_right, inner_smul_right, inner_add_right,
      inner_smul_right]
    ring


/-- The energy-independent density correction on the normalized circle. -/
def layeredLowCircleCorrection (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) : UnitAddCircle → ℝ :=
  circleProfile (layeredEnergyDensityCorrection F (layeredLowOpticalChart F hF hFper hFpos))

/-- The positive coefficient of the squared channel momentum in the
energy-independent normalized circle pencil. -/
def layeredLowCircleB (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) : UnitAddCircle → ℝ :=
  circleProfile (layeredLowTransportedB F B (layeredLowOpticalChart F hF hFper hFpos))

private theorem layeredLowCorrection_smooth_periodic (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) :
    let chart := layeredLowOpticalChart F hF hFper hFpos
    let W := layeredEnergyDensityCorrection F chart
    ContDiff ℝ ∞ W ∧ Periodic W 1 := by
  let c : ℝ → ℝ := fun _ => 1
  let chart := layeredLowOpticalChart F hF hFper hFpos
  exact ⟨layeredEnergyDensityCorrection_smooth F chart hF
    (opticalJacobian_smooth F c hF contDiff_const hFpos (fun _ => zero_lt_one)) hFpos
    (opticalJacobian_pos F c hF.continuous continuous_const hFpos (fun _ => zero_lt_one)),
    layeredEnergyDensityCorrection_periodic F chart hFper (opticalJacobian_periodic F c hFper (fun _ => rfl))⟩

theorem layeredLowCircleCorrection_continuous (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) :
    Continuous (layeredLowCircleCorrection F hF hFper hFpos) := by
  obtain ⟨hs, hp⟩ := layeredLowCorrection_smooth_periodic F hF hFper hFpos
  exact circleProfile_continuous _ hp hs

theorem layeredLowCircleCorrection_smooth_lift (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hFpos : ∀ z, 0 < F z) :
    ContDiff ℝ ∞ (fun z : ℝ => layeredLowCircleCorrection F hF hFper hFpos (z : UnitAddCircle)) := by
  obtain ⟨hs, hp⟩ := layeredLowCorrection_smooth_periodic F hF hFper hFpos
  unfold layeredLowCircleCorrection
  simp_rw [circleProfile_lift _ hp]
  exact hs

theorem layeredLowCircleB_continuous (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hB : ContDiff ℝ ∞ B) (hFper : Periodic F 1) (hBper : Periodic B 1) (hFpos : ∀ z, 0 < F z) :
    Continuous (layeredLowCircleB F B hF hFper hFpos) :=
  circleProfile_continuous _ (layeredLowTransportedB_periodic F B _ hBper)
    (layeredLowTransportedB_smooth F B _ hB)

theorem layeredLowCircleB_smooth_lift (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hB : ContDiff ℝ ∞ B) (hFper : Periodic F 1) (hBper : Periodic B 1) (hFpos : ∀ z, 0 < F z) :
    ContDiff ℝ ∞ (fun z : ℝ => layeredLowCircleB F B hF hFper hFpos (z : UnitAddCircle)) := by
  unfold layeredLowCircleB
  simp_rw [circleProfile_lift _ (layeredLowTransportedB_periodic F B _ hBper)]
  exact layeredLowTransportedB_smooth F B _ hB

theorem layeredLowCircleB_bounds (F B : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFper : Periodic F 1) (hBper : Periodic B 1) (hFpos : ∀ z, 0 < F z)
    {lo hi : ℝ} (hB : ∀ z, lo ≤ B z ∧ B z ≤ hi) (z : UnitAddCircle) :
    layeredLowOpticalScale F * lo ≤ layeredLowCircleB F B hF hFper hFpos z ∧
    layeredLowCircleB F B hF hFper hFpos z ≤ layeredLowOpticalScale F * hi := by
  let y : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ)
  have hy : (y : UnitAddCircle) = z := AddCircle.coe_equivIoc
  rw [← hy]
  let chart := layeredLowOpticalChart F hF hFper hFpos
  have hS := (layeredLowOpticalScale_pos F hF.continuous hFpos).le
  change _ ≤ circleProfile (layeredLowTransportedB F B chart) (y : UnitAddCircle) ∧
    circleProfile (layeredLowTransportedB F B chart) (y : UnitAddCircle) ≤ _
  rw [circleProfile_lift _ (layeredLowTransportedB_periodic F B chart hBper)]
  exact ⟨mul_le_mul_of_nonneg_left (hB (chart.map.symm y)).1 hS,
    mul_le_mul_of_nonneg_left (hB (chart.map.symm y)).2 hS⟩

/-- A nonzero channel of the padded physical shell produces a weak
eigenline for the fixed optical pencil, with energy in the same window
after the common optical scaling. -/
theorem layeredLow_physicalShell_eigenline
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (d : ℝ)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j))
    {a₀ : ℝ} (hd : 0 ≤ d) (ha₀ : 0 < a₀)
    (hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a₀)
    (b : TransversePhase) {E L : ℝ} (hhi : E+L < d*(2*Real.pi)^2)
    (m : ℤ) {x : CellL2}
    (hx : x ∈ paddedTransverseRowShell (layeredTransverseMatrix B 0 F) hG hGsym d ha₀ hell b 0 E L 0)
    (hm : firstChannelL2Projection m x ≠ 0) :
    let Fr := fun z : ℝ => F (z : UnitAddCircle)
    let Br := fun z : ℝ => B (z : UnitAddCircle)
    let hFp : Periodic Fr 1 := fun z => by simp only [Fr, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    let hBp : Periodic Br 1 := fun z => by simp only [Br, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    let W := layeredLowCircleCorrection Fr hFs hFp (fun z => hFpos z)
    let B' := layeredLowCircleB Fr Br hFs hFp (fun z => hFpos z)
    let hW := layeredLowCircleCorrection_continuous Fr hFs hFp (fun z => hFpos z)
    let hB' := layeredLowCircleB_continuous Fr Br hFs hBs hFp hBp (fun z => hFpos z)
    let q := b 0 + 2*Real.pi*(m:ℝ)
    ∃ l : ℝ, |l-E| ≤ L ∧ ∃ u : ShiftedCircleGraph (b 1), u ≠ 0 ∧
      ∀ v : ShiftedCircleGraph (b 1), shiftedCircleWeakForm 1 (q^2) W B' hW hB' v u =
        (↑(layeredLowOpticalScale Fr*l) : ℂ) * inner ℂ (shiftedCircleValue (b 1) v)
          (shiftedCircleValue (b 1) u) := by
  let Fr (z : ℝ) := F (z : UnitAddCircle)
  let Br (z : ℝ) := B (z : UnitAddCircle)
  have hper (V : UnitAddCircle → ℝ) : Periodic (fun z : ℝ => V (z : UnitAddCircle)) 1 :=
    fun z => by simp only [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let k := linkedPhase (shiftedTransversePhase b 0 0) 0 0
  obtain ⟨l,hl,u,hu,hu0,huChannel,hEq⟩ := exists_layeredPhysicalChannel_eigenstate_of_shell
    B F d hG hGsym hG₀ hd ha₀ hell b hhi m hx hm
  obtain ⟨hV,hRank⟩ := layered_physicalChannel_present_rankOne B F hB hF d k m l u hu hu0 huChannel hEq
  let q := b 0 + 2*Real.pi*(m:ℝ)
  have hShift : shiftedTransversePhase b 0 0 = b := by simp [shiftedTransversePhase_eq_add_smul]
  have hk1 : k 1 = b 0 := by
    change linkedPhase (shiftedTransversePhase b 0 0) 0 0 (0 : Fin 2).succ = b 0
    rw [hShift, linkedPhase, Fin.cases_succ]
    simp
  have hk2 : (swapAxialLast k) 0 = b 1 := by
    rw [swapAxialLast_zero]
    change linkedPhase (shiftedTransversePhase b 0 0) 0 0 (1 : Fin 2).succ = b 1
    rw [hShift, linkedPhase, Fin.cases_succ]
    simp
  have hα : axialProfile Fr = fun x => F (x 0) := by
    funext x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    rw [axialProfile_lift Fr (hper F)]
    rfl
  have hvfun : axialProfile (fun z => q^2*Br z) =
      fun x : Cell => (2*Real.pi*(m:ℝ)+k 1)^2*B (x 0) := by
    funext x
    obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
    have hp : Periodic (fun z => q^2*Br z) 1 := fun z => congrArg (q^2*·) (hper B z)
    rw [axialProfile_lift _ hp]
    simp only [q, Br, hk1, torusProjection, add_comm]
  have hV₁ : BoundedPotential (axialProfile (fun z => q^2*Br z)) := hvfun.symm ▸ hV
  have hCong {C D : Cell → ℝ} (hC : BoundedPotential C) (hD : BoundedPotential D)
      (h : C = D) : potentialOperator C hC = potentialOperator D hD := by subst D; rfl
  have hRank' : PresentWithPotential (rankOneAxialField (axialProfile Fr))
      (potentialOperator _ hV₁) (swapAxialLast k) l := by
    rw [hα, hCong hV₁ hV hvfun]
    exact hRank
  obtain ⟨hQ,hNormalized⟩ := layeredLow_rankOne_present_normalized Fr Br hFs hBs
    (hper F) (hper B) (fun z => hFpos z) q l hV₁
  have hCircle := rankOneAxial_present_shiftedCircle
    (layeredLowCircleCorrection Fr hFs (hper F) (fun z => hFpos z))
    (layeredLowCircleB Fr Br hFs (hper F) (fun z => hFpos z))
    (layeredLowCircleCorrection_continuous Fr hFs (hper F) (fun z => hFpos z))
    (layeredLowCircleB_continuous Fr Br hFs hBs (hper F) (hper B) (fun z => hFpos z))
    (q^2) (layeredLowOpticalScale Fr*l) (swapAxialLast k) hQ
    ((hNormalized (swapAxialLast k)).mp hRank')
  rw [hk2] at hCircle
  exact ⟨l,hl,hCircle⟩


end PeriodicAcoustic.Class41
