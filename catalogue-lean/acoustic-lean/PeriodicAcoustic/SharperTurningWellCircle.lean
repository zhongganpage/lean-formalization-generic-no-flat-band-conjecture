import PeriodicAcoustic.SharperTurningWell
import PeriodicAcoustic.Class41CircleIntegralForm
import PeriodicAcoustic.Class69WeakCircleMomentum

/-! The sharpened turning-well floor in the original weak circle graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Interval InnerProductSpace Topology

namespace PeriodicAcoustic.R065

open Class37 Class41 Class69

attribute [local instance] circleHaarMeasureSpace

private abbrev toCircleL2 : C(UnitAddCircle, ℂ) →L[ℂ] AxialCircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ

def circleLayerFloor : C(UnitAddCircle, ℝ) :=
  ⟨fun t => layerFloor (fourier 1 t).re, by unfold layerFloor; fun_prop⟩

def circleWellPotential (R ε : ℝ) : C(UnitAddCircle, ℝ) :=
  ⟨fun t => R*(1-ε*(fourier 1 t).re), by fun_prop⟩

private theorem re_fourier_one (t : ℝ) :
    (fourier 1 (t : UnitAddCircle)).re = Real.cos (2*Real.pi*t) := by
  rw [fourier_coe_apply]
  have he : (2 : ℂ)*(Real.pi : ℂ)*Complex.I*(1 : ℤ)*(t : ℂ)/(1 : ℝ) =
      ((2*Real.pi*t : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem circleLayerFloor_coe (t : ℝ) :
    circleLayerFloor (t : UnitAddCircle) = layerFloor (Real.cos (2*Real.pi*t)) := by
  exact congrArg layerFloor (re_fourier_one t)

theorem circleLayerFloor_le_alpha (q : Cell) :
    circleLayerFloor (q 0) ≤ Class49.alpha q := by
  have hchar : mFourier (Class49.g 1 0 0) q = fourier 1 (q 0) := by
    simp [mFourier,Class49.g,Fin.prod_univ_three]
  change layerFloor (fourier 1 (q 0)).re ≤ _
  simpa only [Class49.cosine,hchar] using layerFloor_le_alpha q

theorem circleWellPotential_coe (R ε t : ℝ) :
    circleWellPotential R ε (t : UnitAddCircle) = R*(1-ε*Real.cos (2*Real.pi*t)) := by
  exact congrArg (fun c => R*(1-ε*c)) (re_fourier_one t)

private theorem circleIntegral_period (g : UnitAddCircle → ℝ) :
    (∫ t in (0 : ℝ)..1, g (t : UnitAddCircle)) = ∫ t, g t ∂AddCircle.haarAddCircle := by
  simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
    AddCircle.intervalIntegral_preimage (1 : ℝ) 0 g

private theorem circleInterval_mass (U : C(UnitAddCircle, ℂ)) :
    (∫ t in (0 : ℝ)..1, Complex.normSq (U (t : UnitAddCircle))) = ‖toCircleL2 U‖^2 := by
  simp only [Complex.normSq_eq_norm_sq]
  rw [circleFourierLp_norm_sq_eq_integral, circleIntegral_period (fun t => ‖U t‖^2)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U] with t ht
  rw [show (toCircleL2 U) t = U t from ht]

private theorem circleInterval_weight (V : C(UnitAddCircle, ℝ)) (U : C(UnitAddCircle, ℂ)) :
    (∫ t in (0 : ℝ)..1, V (t : UnitAddCircle)*Complex.normSq (U (t : UnitAddCircle))) =
      (inner ℂ (toCircleL2 U) (layeredCirclePotential V V.continuous (toCircleL2 U))).re := by
  simp only [Complex.normSq_eq_norm_sq]
  rw [layeredCirclePotential_re_eq_integral, circleIntegral_period (fun t => V t*‖U t‖^2)]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U] with t ht
  rw [show (toCircleL2 U) t = U t from ht]

private theorem integral_rescale (d : ℝ) (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..d, g (t/d)) = d*(∫ t in (0 : ℝ)..1, g t) := by
  simpa only [zero_div, div_self hd.ne', inv_inv, smul_eq_mul] using
    (intervalIntegral.integral_comp_div (a := 0) (b := d) g hd.ne')

private theorem sharper_turningWell_circle_floor_of_continuous (R k ε : ℝ)
    (hR : 0 ≤ R) (hε : ε^2 = 1) (U DU : C(UnitAddCircle, ℂ))
    (hWeak : AxialWeakMomentum (toCircleL2 U) (toCircleL2 DU)) :
    (Real.sqrt (2*(a+b)*R)-1)*‖toCircleL2 U‖^2 ≤
      (1/Real.pi^2) *
        (inner ℂ (toCircleL2 DU+(k : ℂ) • toCircleL2 U)
          (layeredCirclePotential circleLayerFloor circleLayerFloor.continuous
            (toCircleL2 DU+(k : ℂ) • toCircleL2 U))).re +
        (inner ℂ (toCircleL2 U)
          (layeredCirclePotential (circleWellPotential R ε) (circleWellPotential R ε).continuous
            (toCircleL2 U))).re := by
  let d := 2*Real.pi
  have hd : 0 < d := by dsimp [d]; positivity
  let W := DU+(k : ℂ) • U
  let F (t : ℝ) := U ((t/d : ℝ) : UnitAddCircle)
  let G (t : ℝ) := Complex.I*DU ((t/d : ℝ) : UnitAddCircle)/(d : ℂ)
  have hG : Continuous G := by
    unfold G
    have hDU := DU.continuous.comp (AddCircle.continuous_mk' 1)
    exact (hDU.comp (continuous_id.div_const d) |>.const_mul Complex.I).div_const _
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hlin : HasDerivAt (fun r : ℝ => r/d) (1/d) t := (hasDerivAt_id t).div_const d
    have hDU := axialWeakMomentum_hasDerivAt hWeak U DU rfl rfl (t/d)
    simpa only [F,G,Function.comp_def,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv,
      div_eq_mul_inv,one_mul,mul_comm] using hDU.scomp t hlin
  have hTw (t : ℝ) :
      twistedDerivative (k/d) (F t) (G t) =
        ((1/d : ℝ) : ℂ)*Complex.I*W ((t/d : ℝ) : UnitAddCircle) := by
    simp only [twistedDerivative,F,G,W,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hd.ne']
  have hnorm (t : ℝ) : Complex.normSq (twistedDerivative (k/d) (F t) (G t)) =
      (1/d)^2*Complex.normSq (W ((t/d : ℝ) : UnitAddCircle)) := by
    rw [hTw, map_mul, map_mul, Complex.normSq_I, mul_one, Complex.normSq_ofReal]
    rw [pow_two]
  let kinetic (t : ℝ) := circleLayerFloor (t : UnitAddCircle)*
    Complex.normSq (W (t : UnitAddCircle))
  let potential (t : ℝ) := circleWellPotential R ε (t : UnitAddCircle)*
    Complex.normSq (U (t : UnitAddCircle))
  have hc (t : ℝ) : Real.cos (2*Real.pi*(t/d)) = Real.cos t := by
    congr 1
    change d*(t/d) = t
    field_simp [hd.ne']
  have hEnergy (t : ℝ) :
      4*layerFloor (Real.cos t)*Complex.normSq (twistedDerivative (k/d) (F t) (G t)) +
          R*(1-ε*Real.cos t)*Complex.normSq (F t) =
        (4*(1/d)^2*kinetic (t/d)+potential (t/d)) := by
    rw [hnorm]
    simp only [kinetic,potential,circleLayerFloor_coe,circleWellPotential_coe,hc,F]
    ring
  have hFloor := sharper_turningWell_interval_floor_sign R (k/d) ε hR hε F G hFG hG
  simp_rw [hEnergy] at hFloor
  change (Real.sqrt (2*(a+b)*R)-1) *
      (∫ t in (0 : ℝ)..d, (fun r : ℝ => Complex.normSq (U (r : UnitAddCircle))) (t/d)) ≤
    ∫ t in (0 : ℝ)..d, (fun r => 4*(1/d)^2*kinetic r+potential r) (t/d) at hFloor
  rw [integral_rescale d hd (fun r : ℝ => Complex.normSq (U (r : UnitAddCircle))),
      integral_rescale d hd (fun r => 4*(1/d)^2*kinetic r+potential r),
      ← mul_assoc, mul_comm _ d, mul_assoc] at hFloor
  have h := (mul_le_mul_iff_right₀ hd).mp hFloor
  have hK : Continuous kinetic := by
    unfold kinetic
    exact (circleLayerFloor.continuous.comp (AddCircle.continuous_mk' 1)).mul
      (Complex.continuous_normSq.comp (W.continuous.comp (AddCircle.continuous_mk' 1)))
  have hP : Continuous potential := by
    unfold potential
    exact ((circleWellPotential R ε).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (Complex.continuous_normSq.comp (U.continuous.comp (AddCircle.continuous_mk' 1)))
  rw [intervalIntegral.integral_add ((hK.const_mul _).intervalIntegrable _ _)
      (hP.intervalIntegrable _ _), intervalIntegral.integral_const_mul, circleInterval_mass,
      show (∫ t in (0 : ℝ)..1, kinetic t) = _ from circleInterval_weight circleLayerFloor W,
      show (∫ t in (0 : ℝ)..1, potential t) = _ from circleInterval_weight (circleWellPotential R ε) U] at h
  have hScale : 4*(1/d)^2 = 1/Real.pi^2 := by
    unfold d
    field_simp [Real.pi_ne_zero]
    norm_num
  have hW : toCircleL2 W = toCircleL2 DU+(k : ℂ) • toCircleL2 U := by
    simp only [W, map_add, map_smul]
  rwa [hScale,hW] at h

private theorem unshiftWeakMomentum {k : ℝ} (u : ShiftedCircleGraph k) :
    AxialWeakMomentum (shiftedCircleValue k u)
      (shiftedCircleMomentum k u-(k : ℂ) • shiftedCircleValue k u) := by
  intro n
  rw [← fourierBasis_repr]
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fourierBasis_repr,
    shiftedCircleMomentum_coeff, Complex.ofReal_add]
  ring

private def fourierPartial (J : Finset ℤ) (f : AxialCircleL2) : C(UnitAddCircle, ℂ) :=
  ∑ n ∈ J, fourierCoeff f n • fourier n

private theorem fourierPartial_toLp (J : Finset ℤ) (f : AxialCircleL2) :
    toCircleL2 (fourierPartial J f) = ∑ n ∈ J, fourierCoeff f n • fourierBasis n := by
  rw [fourierPartial, map_sum]
  simp only [map_smul, coe_fourierBasis]

private theorem fourierPartial_coeff (J : Finset ℤ) (f : AxialCircleL2) (n : ℤ) :
    fourierCoeff (toCircleL2 (fourierPartial J f)) n =
      if n ∈ J then fourierCoeff f n else 0 := by
  classical
  rw [fourierPartial_toLp, ← fourierBasis_repr, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ J
  · rw [ite_eq_left hn, Finset.sum_eq_single n]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · exact fun h => False.elim (h hn)
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro j hj
    apply ite_eq_right
    intro h
    exact hn (h.symm ▸ hj)

private theorem fourierPartial_tendsto (f : AxialCircleL2) :
    Tendsto (fun J : Finset ℤ => toCircleL2 (fourierPartial J f)) atTop (𝓝 f) := by
  simp only [fourierPartial_toLp]
  change HasSum (fun n => fourierCoeff f n • fourierBasis n) f
  simpa only [fourierBasis_repr] using fourierBasis.hasSum_repr f

/-- The sharper floor holds in units of π² for every row of the full
weak shifted circle graph, for both signs and every real covariant shift. -/
theorem sharper_turningWell_shiftedCircleGraph_floor (R k ε : ℝ)
    (hR : 0 ≤ R) (hε : ε^2 = 1) (u : ShiftedCircleGraph k) :
    (Real.sqrt (2*(a+b)*R)-1)*shiftedCircleMass u ≤
      (1/Real.pi^2) *
        (inner ℂ (shiftedCircleMomentum k u)
          (layeredCirclePotential circleLayerFloor circleLayerFloor.continuous
            (shiftedCircleMomentum k u))).re +
        (inner ℂ (shiftedCircleValue k u)
          (layeredCirclePotential (circleWellPotential R ε) (circleWellPotential R ε).continuous
            (shiftedCircleValue k u))).re := by
  let f := shiftedCircleValue k u
  let d := shiftedCircleMomentum k u-(k : ℂ) • f
  let K := layeredCirclePotential circleLayerFloor circleLayerFloor.continuous
  let P := layeredCirclePotential (circleWellPotential R ε) (circleWellPotential R ε).continuous
  let p (w : AxialCircleL2 × AxialCircleL2) := w.2+(k : ℂ) • w.1
  let h (w : AxialCircleL2 × AxialCircleL2) := (Real.sqrt (2*(a+b)*R)-1)*‖w.1‖^2
  let q (w : AxialCircleL2 × AxialCircleL2) :=
    (1/Real.pi^2)*(inner ℂ (p w) (K (p w))).re+(inner ℂ w.1 (P w.1)).re
  have hh : Continuous h := by dsimp only [h]; fun_prop
  have hq : Continuous q := by dsimp only [q,p]; fun_prop
  have hle : h (f,d) ≤ q (f,d) := by
    apply (isClosed_le hh hq).mem_of_tendsto
      ((fourierPartial_tendsto f).prodMk_nhds (fourierPartial_tendsto d))
    apply Eventually.of_forall
    intro J
    apply sharper_turningWell_circle_floor_of_continuous R k ε hR hε
    intro n
    rw [fourierPartial_coeff, fourierPartial_coeff]
    have hWeak := unshiftWeakMomentum u n
    change fourierCoeff d n = ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*fourierCoeff f n at hWeak
    rw [hWeak]
    split <;> simp
  have hp : p (f,d) = shiftedCircleMomentum k u := sub_add_cancel _ _
  simpa only [h,q,hp,shiftedCircleMass,f,K,P] using hle

end PeriodicAcoustic.R065
