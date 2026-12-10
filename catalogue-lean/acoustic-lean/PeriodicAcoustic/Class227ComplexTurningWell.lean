import PeriodicAcoustic.Class227TurningWell

/-! The angular turning-well estimate on the unit interval for complex
states with any real axial twist. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class227

private theorem angularSquareCompletion (a R p q x y X Y u v : ℝ)
    (hp : p^2 = a) (hq : q^2 = R/2) (hTrig : u^2+v^2 = 1) :
    (p*X+q*u*x)^2+(p*Y+q*u*y)^2+(q*(1-v)-p/2)^2*(x^2+y^2) =
      a*(X^2+Y^2)+R*(1-v)*(x^2+y^2)-(p*q-a/4)*(x^2+y^2)+
        p*q*(v*(x^2+y^2)+2*u*(x*X+y*Y)) := by
  linear_combination (X^2+Y^2+(x^2+y^2)/4)*hp +
    2*(1-v)*(x^2+y^2)*hq + q^2*(x^2+y^2)*hTrig

private theorem complexNorm_sq (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The kinetic variable is the shifted axial momentum divided by
`2π`. The real twist cancels from the derivative of the mass. -/
theorem complexTurningWell_unitInterval_floor (a R β σ : ℝ)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hσ : σ^2 = 1) (f g : ℝ → ℂ)
    (hfg : ∀ t, HasDerivAt f
      (((2*Real.pi : ℝ) : ℂ)*Complex.I*(g t-(β : ℂ)*f t)) t)
    (hg : Continuous g) :
    (Real.sqrt a*Real.sqrt (R/2)-a/4)*(∫ t in (0 : ℝ)..1, ‖f t‖^2) ≤
      ∫ t in (0 : ℝ)..1, a*‖g t‖^2+R*(1-σ*Real.cos (2*Real.pi*t))*‖f t‖^2 := by
  let τ := 2*Real.pi
  let p := Real.sqrt a
  let q := Real.sqrt (R/2)
  let μ := p*q
  let mass (t : ℝ) := (f t).re^2+(f t).im^2
  let energy (t : ℝ) := a*‖g t‖^2+R*(1-σ*Real.cos (τ*t))*mass t
  let term (t : ℝ) := Real.cos (τ*t)*mass t+
    2*Real.sin (τ*t)*((f t).re*(-(g t).im)+(f t).im*(g t).re)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hfg t).continuousAt
  have hmass : Continuous mass := by dsimp [mass]; fun_prop
  have henergy : Continuous energy := by dsimp [energy]; fun_prop
  have hterm : Continuous term := by dsimp [term]; fun_prop
  have hMassDeriv (t : ℝ) : HasDerivAt mass
      (2*τ*((f t).re*(-(g t).im)+(f t).im*(g t).re)) t := by
    let d := (τ : ℂ)*Complex.I*(g t-(β : ℂ)*f t)
    have hr : HasDerivAt (fun s => (f s).re) d.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hfg t)
    have hi : HasDerivAt (fun s => (f s).im) d.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hfg t)
    have hEq : 2*τ*((f t).re*(-(g t).im)+(f t).im*(g t).re) =
        2*(f t).re*d.re+2*(f t).im*d.im := by
      simp only [d, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hEq]
    simpa only [mass, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hr.fun_pow 2).fun_add (hi.fun_pow 2)
  have hDeriv (t : ℝ) : HasDerivAt
      (fun s => (τ⁻¹*Real.sin (τ*s))*mass s) (term t) t := by
    have hLin : HasDerivAt (fun s : ℝ => τ*s) τ t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul τ
    have hSin := ((Real.hasDerivAt_sin (τ*t)).comp t hLin).const_mul τ⁻¹
    have hEq : term t = (τ⁻¹*(Real.cos (τ*t)*τ))*mass t+
        (τ⁻¹*Real.sin (τ*t))*(2*τ*((f t).re*(-(g t).im)+(f t).im*(g t).re)) := by
      dsimp only [term]
      field_simp [hτ.ne']
    rw [hEq]
    exact hSin.mul (hMassDeriv t)
  have hTerm0 : (∫ t in (0 : ℝ)..1, term t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)
      (hterm.intervalIntegrable _ _)]
    simp [τ]
  have hp : p^2 = a := Real.sq_sqrt ha
  have hq : q^2 = R/2 := Real.sq_sqrt (by positivity)
  have hpoint (t : ℝ) : 0 ≤ energy t-(μ-a/4)*mass t+(μ*σ)*term t := by
    have hTrig : (σ*Real.sin (τ*t))^2+(σ*Real.cos (τ*t))^2 = 1 := by
      simp only [mul_pow, hσ, one_mul, Real.sin_sq_add_cos_sq]
    calc
      0 ≤ (p*(-(g t).im)+q*(σ*Real.sin (τ*t))*(f t).re)^2 +
          (p*(g t).re+q*(σ*Real.sin (τ*t))*(f t).im)^2 +
          (q*(1-σ*Real.cos (τ*t))-p/2)^2*mass t := by
        have hm : 0 ≤ mass t := by dsimp [mass]; positivity
        positivity
      _ = _ := by
        change (p*(-(g t).im)+q*(σ*Real.sin (τ*t))*(f t).re)^2 +
          (p*(g t).re+q*(σ*Real.sin (τ*t))*(f t).im)^2 +
          (q*(1-σ*Real.cos (τ*t))-p/2)^2*((f t).re^2+(f t).im^2) = _
        rw [angularSquareCompletion a R p q _ _ _ _ _ _ hp hq hTrig]
        dsimp only [energy, mass, μ, term]
        rw [complexNorm_sq]
        ring
  have hI := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    (f := fun _ => 0) (g := fun t => energy t-(μ-a/4)*mass t+(μ*σ)*term t)
    intervalIntegrable_const
    (((henergy.sub (hmass.const_mul _)).add (hterm.const_mul _)).intervalIntegrable _ _)
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add (f := fun t => energy t-(μ-a/4)*mass t)
      (g := fun t => (μ*σ)*term t)
      ((henergy.sub (hmass.const_mul _)).intervalIntegrable _ _)
      ((hterm.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_sub (f := energy) (g := fun t => (μ-a/4)*mass t)
      (henergy.intervalIntegrable _ _) ((hmass.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hTerm0] at hI
  simp only [intervalIntegral.integral_zero, mul_zero, add_zero] at hI
  simpa only [complexNorm_sq, mass, energy, μ, p, q, τ] using sub_nonneg.mp hI


end PeriodicAcoustic.Class227
