import PeriodicAcoustic.Class69WeakCircleMomentum

/-! A scalar weak channel has a classical value/flux system on the
real line with the exact complex Bloch multiplier. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

/-- The scalar first-order system in the periodic weak Fourier graph. -/
structure WeakScalarFlux (a W : C(UnitAddCircle,ℝ)) (k : ℂ) where
  value : AxialCircleL2
  flux : AxialCircleL2
  valueMomentum : AxialCircleL2
  fluxMomentum : AxialCircleL2
  value_momentum : AxialWeakMomentum value valueMomentum
  flux_momentum : AxialWeakMomentum flux fluxMomentum
  flux_ae : ∀ᵐ t ∂(volume : Measure UnitAddCircle),
    flux t = (a t:ℂ)*(valueMomentum t+k*value t)
  equation_ae : ∀ᵐ t ∂(volume : Measure UnitAddCircle),
    fluxMomentum t+k*flux t+(W t:ℂ)*value t = 0

/-- Both weak states have continuous periodic representatives, and
their classical derivatives obey the corresponding first-order system. -/
theorem WeakScalarFlux.exists_continuous_system {a W : C(UnitAddCircle,ℝ)} {k : ℂ}
    (u : WeakScalarFlux a W k) (ha : ∀ t, 0 < a t) :
    ∃ U P : C(UnitAddCircle,ℂ), ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = u.value ∧
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ P = u.flux ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => U (s:UnitAddCircle))
        (Complex.I*(P (t:UnitAddCircle)/(a (t:UnitAddCircle):ℂ)-k*U (t:UnitAddCircle))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => P (s:UnitAddCircle))
        (Complex.I*(-k*P (t:UnitAddCircle)-(W (t:UnitAddCircle):ℂ)*U (t:UnitAddCircle))) t) := by
  obtain ⟨U,hU⟩ := axialWeakMomentum_exists_continuous u.value_momentum
  obtain ⟨P,hP⟩ := axialWeakMomentum_exists_continuous u.flux_momentum
  have ha' (t : UnitAddCircle) : (a t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha t).ne'
  let DU : C(UnitAddCircle,ℂ) := ⟨fun t => P t/(a t:ℂ)-k*U t,
    (P.continuous.div (Complex.continuous_ofReal.comp a.continuous) ha').sub
      (continuous_const.mul U.continuous)⟩
  let DP : C(UnitAddCircle,ℂ) := ⟨fun t => -k*P t-(W t:ℂ)*U t,
    (continuous_const.mul P.continuous).sub ((Complex.continuous_ofReal.comp W.continuous).mul U.continuous)⟩
  have hUae : ∀ᵐ t ∂(volume : Measure UnitAddCircle), u.value t = U t := by
    have h := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle U
    rw [hU] at h
    exact h
  have hPae : ∀ᵐ t ∂(volume : Measure UnitAddCircle), u.flux t = P t := by
    have h := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle P
    rw [hP] at h
    exact h
  have hDU : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ DU = u.valueMomentum := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle DU,
      hUae,hPae,u.flux_ae] with t hdu hu hp hflux
    rw [hdu]
    change P t/(a t:ℂ)-k*U t = u.valueMomentum t
    rw [← hu,← hp,hflux]
    field_simp [ha' t]
    ring
  have hDP : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ DP = u.fluxMomentum := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle DP,
      hUae,hPae,u.equation_ae] with t hdp hu hp heq
    rw [hdp]
    change -k*P t-(W t:ℂ)*U t = u.fluxMomentum t
    rw [← hu,← hp]
    linear_combination -heq
  exact ⟨U,P,hU,hP,
    fun t => axialWeakMomentum_hasDerivAt u.value_momentum U DU hU hDU t,
    fun t => axialWeakMomentum_hasDerivAt u.flux_momentum P DP hP hDP t⟩

def scalarBlochGauge (k : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*k*(t:ℂ))

private theorem scalarBlochGauge_hasDerivAt (k : ℂ) (t : ℝ) :
    HasDerivAt (scalarBlochGauge k) (Complex.I*k*scalarBlochGauge k t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I*k)).cexp
  change HasDerivAt (scalarBlochGauge k)
    (scalarBlochGauge k t*(Complex.I*k*((1:ℝ):ℂ))) t at h
  simpa only [Complex.ofReal_one,mul_one,mul_comm (scalarBlochGauge k t)] using h

private theorem scalarBlochGauge_add_one (k : ℂ) (t : ℝ) :
    scalarBlochGauge k (t+1) = Complex.exp (k*Complex.I)*scalarBlochGauge k t := by
  unfold scalarBlochGauge
  rw [show Complex.I*k*((t+1:ℝ):ℂ) = k*Complex.I+Complex.I*k*(t:ℂ) by push_cast; ring,
    Complex.exp_add]

/-- Undoing the complex axial gauge gives the actual classical value and
flux. These are the variables in the determinant-one real monodromy. -/
theorem WeakScalarFlux.exists_classicalBlochFlux {a W : C(UnitAddCircle,ℝ)} {k : ℂ}
    (u : WeakScalarFlux a W k) (ha : ∀ t, 0 < a t) :
    ∃ U : C(UnitAddCircle,ℂ), ∃ f p : ℝ → ℂ,
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = u.value ∧
      (∀ t, f t = scalarBlochGauge k t*U (t:UnitAddCircle)) ∧
      (∀ t : ℝ, HasDerivAt f ((((a (t:UnitAddCircle))⁻¹:ℝ):ℂ)*p t) t) ∧
      (∀ t : ℝ, HasDerivAt p ((W (t:UnitAddCircle):ℂ)*f t) t) ∧
      (∀ t, f (t+1) = Complex.exp (k*Complex.I)*f t) ∧
      (∀ t, p (t+1) = Complex.exp (k*Complex.I)*p t) := by
  obtain ⟨U,P,hU,_,hUd,hPd⟩ := u.exists_continuous_system ha
  let f (t : ℝ) := scalarBlochGauge k t*U (t:UnitAddCircle)
  let p (t : ℝ) := Complex.I*(scalarBlochGauge k t*P (t:UnitAddCircle))
  refine ⟨U,f,p,hU,fun _ => rfl,?_,?_,?_,?_⟩
  · intro t
    have h := (scalarBlochGauge_hasDerivAt k t).mul (hUd t)
    change HasDerivAt f _ t at h
    convert h using 1
    simp only [p,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  · intro t
    have h := ((scalarBlochGauge_hasDerivAt k t).mul (hPd t)).const_mul Complex.I
    change HasDerivAt p _ t at h
    convert h using 1
    change _ =
      Complex.I*((Complex.I*k*scalarBlochGauge k t)*P (t:UnitAddCircle)+
        scalarBlochGauge k t*(Complex.I*(-k*P (t:UnitAddCircle)-(W (t:UnitAddCircle):ℂ)*U (t:UnitAddCircle))))
    rw [show Complex.I*((Complex.I*k*scalarBlochGauge k t)*P (t:UnitAddCircle)+
      scalarBlochGauge k t*(Complex.I*(-k*P (t:UnitAddCircle)-(W (t:UnitAddCircle):ℂ)*U (t:UnitAddCircle)))) =
      -(Complex.I*Complex.I)*((W (t:UnitAddCircle):ℂ)*f t) by unfold f; ring,Complex.I_mul_I,neg_neg,one_mul]
  · intro t
    simp only [f,scalarBlochGauge_add_one,AddCircle.coe_add,AddCircle.coe_period,add_zero,mul_assoc]
  · intro t
    simp only [p,scalarBlochGauge_add_one,AddCircle.coe_add,AddCircle.coe_period,add_zero]
    ring

end PeriodicAcoustic.Class69
