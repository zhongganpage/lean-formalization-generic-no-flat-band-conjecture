import PeriodicAcoustic.Class227ComplexTurningWell
import PeriodicAcoustic.Class41CircleIntegralForm
import PeriodicAcoustic.Class69WeakCircleMomentum

/-! The complex angular turning-well estimate on the physical weak
Fourier graph, by approximation of both value and axial momentum. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped Interval InnerProductSpace Topology

namespace PeriodicAcoustic.Class227

open Class37 Class41 Class69

attribute [local instance] circleHaarMeasureSpace

def angularTurningPotential (R σ : ℝ) : C(UnitAddCircle, ℝ) :=
  ⟨fun t => R*(1-σ*(fourier 1 t).re), by fun_prop⟩

theorem angularTurningPotential_coe (R σ t : ℝ) :
    angularTurningPotential R σ (t : UnitAddCircle) = R*(1-σ*Real.cos (2*Real.pi*t)) := by
  change R*(1-σ*(fourier 1 (t : UnitAddCircle)).re) = _
  rw [fourier_coe_apply]
  have he : (2 : ℂ)*(Real.pi : ℂ)*Complex.I*(1 : ℤ)*(t : ℂ)/(1 : ℝ) =
      ((2*Real.pi*t : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  rw [he]
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem unshiftTurningCircle {k : ℝ} (u : ShiftedCircleGraph k) :
    AxialWeakMomentum (shiftedCircleValue k u)
      (shiftedCircleMomentum k u-(k : ℂ) • shiftedCircleValue k u) := by
  intro n
  rw [← fourierBasis_repr]
  simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, fourierBasis_repr,
    shiftedCircleMomentum_coeff, Complex.ofReal_add]
  ring

private abbrev toCircleL2 : C(UnitAddCircle, ℂ) →L[ℂ] AxialCircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ

private theorem circleInterval_mass (U : C(UnitAddCircle, ℂ)) :
    (∫ t in (0 : ℝ)..1, ‖U (t : UnitAddCircle)‖^2) = ‖toCircleL2 U‖^2 := by
  rw [circleFourierLp_norm_sq_eq_integral]
  have h : (∫ t in (0 : ℝ)..1, ‖U (t : UnitAddCircle)‖^2) =
      ∫ t : UnitAddCircle, ‖U t‖^2 ∂AddCircle.haarAddCircle := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
      AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun t : UnitAddCircle => ‖U t‖^2)
  rw [h]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U] with t ht
  rw [show (toCircleL2 U) t = U t from ht]

private theorem turningPotential_interval (R σ : ℝ) (U : C(UnitAddCircle, ℂ)) :
    (∫ t in (0 : ℝ)..1, R*(1-σ*Real.cos (2*Real.pi*t))*‖U (t : UnitAddCircle)‖^2) =
      (inner ℂ (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U)
        (layeredCirclePotential (angularTurningPotential R σ) (angularTurningPotential R σ).continuous
          (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U))).re := by
  let V := angularTurningPotential R σ
  rw [layeredCirclePotential_re_eq_integral]
  have hInt : (∫ t in (0 : ℝ)..1, V (t : UnitAddCircle)*‖U (t : UnitAddCircle)‖^2) =
      ∫ t : UnitAddCircle, V t*‖U t‖^2 ∂AddCircle.haarAddCircle := by
    simpa only [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] using
      AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun t : UnitAddCircle => V t*‖U t‖^2)
  simp_rw [← angularTurningPotential_coe R σ]
  rw [hInt]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U] with t ht
  rw [ht]

private theorem complexTurningWell_circle_floor_of_continuous (a R k σ : ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hσ : σ^2 = 1) (U DU : C(UnitAddCircle, ℂ))
    (hWeak : AxialWeakMomentum (toCircleL2 U) (toCircleL2 DU)) :
    (Real.sqrt a*Real.sqrt (R/2)-a/4)*‖toCircleL2 U‖^2 ≤
      (a/(2*Real.pi)^2)*‖toCircleL2 DU+(k : ℂ) • toCircleL2 U‖^2 +
        (inner ℂ (toCircleL2 U)
          (layeredCirclePotential (angularTurningPotential R σ) (angularTurningPotential R σ).continuous
            (toCircleL2 U))).re := by
  let τ := 2*Real.pi
  let G : C(UnitAddCircle, ℂ) := (τ⁻¹ : ℂ) • (DU+(k : ℂ) • U)
  let f (t : ℝ) := U (t : UnitAddCircle)
  let g (t : ℝ) := G (t : UnitAddCircle)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hf : Continuous f := U.continuous.comp (AddCircle.continuous_mk' 1)
  have hg : Continuous g := G.continuous.comp (AddCircle.continuous_mk' 1)
  have hfg (t : ℝ) : HasDerivAt f
      ((τ : ℂ)*Complex.I*(g t-((k/τ : ℝ) : ℂ)*f t)) t := by
    have hd := axialWeakMomentum_hasDerivAt hWeak U DU rfl rfl t
    have hEq : Complex.I*DU (t : UnitAddCircle) =
        (τ : ℂ)*Complex.I*(g t-((k/τ : ℝ) : ℂ)*f t) := by
      simp only [g, G, f, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
        Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
      ring
    exact hEq ▸ hd
  have hFloor := complexTurningWell_unitInterval_floor a R (k/τ) σ ha hR hσ f g hfg hg
  let W := fun t : ℝ => R*(1-σ*Real.cos (2*Real.pi*t))*‖f t‖^2
  have hW : Continuous W := by dsimp only [W]; fun_prop
  rw [intervalIntegral.integral_add (f := fun t => a*‖g t‖^2) (g := W)
      (((hg.norm.pow 2).const_mul a).intervalIntegrable _ _) (hW.intervalIntegrable _ _)] at hFloor
  rw [intervalIntegral.integral_const_mul, show (∫ t in (0 : ℝ)..1, ‖f t‖^2) = _ from
      circleInterval_mass U, show (∫ t in (0 : ℝ)..1, ‖g t‖^2) = _ from
      circleInterval_mass G, show (∫ t in (0 : ℝ)..1, W t) = _ from
      turningPotential_interval R σ U] at hFloor
  have hG : toCircleL2 G = (τ⁻¹ : ℂ) • (toCircleL2 DU+(k : ℂ) • toCircleL2 U) := by
    simp only [G, map_add, map_smul]
  rw [hG, norm_smul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hτ), mul_pow] at hFloor
  simpa only [τ, ← inv_pow, div_eq_mul_inv, mul_assoc] using hFloor

private def turningFourierPartial (J : Finset ℤ) (f : AxialCircleL2) : C(UnitAddCircle, ℂ) :=
  ∑ n ∈ J, fourierCoeff f n • fourier n

private theorem turningFourierPartial_toLp (J : Finset ℤ) (f : AxialCircleL2) :
    toCircleL2 (turningFourierPartial J f) = ∑ n ∈ J, fourierCoeff f n • fourierBasis n := by
  rw [turningFourierPartial, map_sum]
  simp only [map_smul, coe_fourierBasis]

private theorem turningFourierPartial_coeff (J : Finset ℤ) (f : AxialCircleL2) (n : ℤ) :
    fourierCoeff (toCircleL2 (turningFourierPartial J f)) n =
      if n ∈ J then fourierCoeff f n else 0 := by
  classical
  rw [turningFourierPartial_toLp, ← fourierBasis_repr, map_sum, lp.coeFn_sum, Finset.sum_apply]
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

private theorem turningFourierPartial_tendsto (f : AxialCircleL2) :
    Tendsto (fun J : Finset ℤ => toCircleL2 (turningFourierPartial J f)) atTop (𝓝 f) := by
  simp only [turningFourierPartial_toLp]
  change HasSum (fun n => fourierCoeff f n • fourierBasis n) f
  simpa only [fourierBasis_repr] using fourierBasis.hasSum_repr f

/-- The covariant turning-well floor holds on the full one-dimensional
weak graph, for both signs and every real shift. -/
theorem complexTurningWell_shiftedCircleGraph_floor (a R k σ : ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hσ : σ^2 = 1) (u : ShiftedCircleGraph k) :
    (Real.sqrt a*Real.sqrt (R/2)-a/4)*shiftedCircleMass u ≤
      (a/(2*Real.pi)^2)*‖shiftedCircleMomentum k u‖^2 +
        (inner ℂ (shiftedCircleValue k u)
          (layeredCirclePotential (angularTurningPotential R σ) (angularTurningPotential R σ).continuous
            (shiftedCircleValue k u))).re := by
  let f := shiftedCircleValue k u
  let d := shiftedCircleMomentum k u-(k : ℂ) • f
  let F (J : Finset ℤ) := toCircleL2 (turningFourierPartial J f)
  let D (J : Finset ℤ) := toCircleL2 (turningFourierPartial J d)
  let P := layeredCirclePotential (angularTurningPotential R σ) (angularTurningPotential R σ).continuous
  let h (w : AxialCircleL2 × AxialCircleL2) := (Real.sqrt a*Real.sqrt (R/2)-a/4)*‖w.1‖^2
  let q (w : AxialCircleL2 × AxialCircleL2) := (a/(2*Real.pi)^2)*‖w.2+(k : ℂ) • w.1‖^2 +
    (inner ℂ w.1 (P w.1)).re
  have hh : Continuous h := by dsimp only [h]; fun_prop
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hle : h (f,d) ≤ q (f,d) := by
    apply (isClosed_le hh hq).mem_of_tendsto
      ((turningFourierPartial_tendsto f).prodMk_nhds (turningFourierPartial_tendsto d))
    apply Eventually.of_forall
    intro J
    apply complexTurningWell_circle_floor_of_continuous a R k σ ha hR hσ
    intro n
    rw [turningFourierPartial_coeff, turningFourierPartial_coeff]
    have hWeak := unshiftTurningCircle u n
    change fourierCoeff d n = ((2*Real.pi*(n : ℝ) : ℝ) : ℂ)*fourierCoeff f n at hWeak
    rw [hWeak]
    split <;> simp
  change (Real.sqrt a*Real.sqrt (R/2)-a/4)*‖shiftedCircleValue k u‖^2 ≤
    (a/(2*Real.pi)^2)*‖(shiftedCircleMomentum k u-(k : ℂ) • shiftedCircleValue k u)+
      (k : ℂ) • shiftedCircleValue k u‖^2 + _ at hle
  rw [sub_add_cancel] at hle
  exact hle


end PeriodicAcoustic.Class227
