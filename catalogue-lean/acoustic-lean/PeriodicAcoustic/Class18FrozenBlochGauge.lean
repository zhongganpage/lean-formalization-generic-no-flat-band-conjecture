import PeriodicAcoustic.Class18FrozenForcedBound
import PeriodicAcoustic.Class69WeakFluxSystem

/-! The fixed complex Bloch phase gives a quantitative frozen channel
estimate for the forced periodic value/flux system. -/

noncomputable section

open MeasureTheory Set UnitAddTorus

namespace PeriodicAcoustic.Class18

open Class69

def frozenAxialPhase : ℂ := (Real.pi:ℂ)/2+Complex.I

def frozenBlochGauge (t : ℝ) : ℂ := scalarBlochGauge frozenAxialPhase t

private theorem frozenBlochGauge_hasDerivAt (t : ℝ) :
    HasDerivAt frozenBlochGauge (Complex.I*frozenAxialPhase*frozenBlochGauge t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I*frozenAxialPhase)).cexp
  change HasDerivAt frozenBlochGauge
    (frozenBlochGauge t*(Complex.I*frozenAxialPhase*((1:ℝ):ℂ))) t at h
  simpa only [Complex.ofReal_one,mul_one,mul_comm (frozenBlochGauge t)] using h

theorem frozenBlochGauge_zero : frozenBlochGauge 0 = 1 := by
  simp [frozenBlochGauge,scalarBlochGauge]

theorem frozenBlochGauge_one : frozenBlochGauge 1 = frozenSourceMultiplier := by
  unfold frozenBlochGauge scalarBlochGauge frozenAxialPhase frozenSourceMultiplier
  rw [Complex.ofReal_one,mul_one,mul_comm Complex.I,sourceBlochMultiplier_eq]

theorem norm_frozenBlochGauge (t : ℝ) : ‖frozenBlochGauge t‖ = Real.exp (-t) := by
  rw [frozenBlochGauge,scalarBlochGauge,Complex.norm_exp]
  unfold frozenAxialPhase
  congr 1
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]

theorem frozen_source_forced_classical_gauge
    (a W : ℝ → ℝ) (u p f₀ f₁ : ℝ → ℂ)
    (hu : ∀ t, HasDerivAt u (Complex.I*((a t:ℂ)*p t-frozenAxialPhase*u t+f₁ t)) t)
    (hp : ∀ t, HasDerivAt p (Complex.I*(-frozenAxialPhase*p t-(W t:ℂ)*u t+f₀ t)) t)
    (hu₁ : u 1 = u 0) (hp₁ : p 1 = p 0) :
    let U (t : ℝ) := frozenBlochGauge t*u t
    let P (t : ℝ) := Complex.I*(frozenBlochGauge t*p t)
    (∀ t, HasDerivAt U ((a t:ℂ)*P t+Complex.I*frozenBlochGauge t*f₁ t) t) ∧
    (∀ t, HasDerivAt P ((W t:ℂ)*U t-frozenBlochGauge t*f₀ t) t) ∧
    U 1 = frozenSourceMultiplier*U 0 ∧ P 1 = frozenSourceMultiplier*P 0 := by
  intro U P
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have h := (frozenBlochGauge_hasDerivAt t).mul (hu t)
    change HasDerivAt U _ t at h
    convert h using 1
    dsimp only [P]
    ring
  · intro t
    have h := ((frozenBlochGauge_hasDerivAt t).mul (hp t)).const_mul Complex.I
    change HasDerivAt P _ t at h
    convert h using 1
    dsimp only [U]
    have hI : Complex.I^2 = -1 := Complex.I_sq
    linear_combination (frozenBlochGauge t*((W t:ℂ)*u t-f₀ t))*hI
  · simp [U,hu₁,frozenBlochGauge_one,frozenBlochGauge_zero]
  · simp [P,hp₁,frozenBlochGauge_one,frozenBlochGauge_zero]
    ring

theorem frozen_source_forced_periodic_state_bound
    (a W : ℝ → ℝ) (F : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hInitial : F 0 = 1)
    (hValue : ∀ t j, HasDerivAt (fun s => F s 0 j) (a t*F t 1 j) t)
    (hFlux : ∀ t j, HasDerivAt (fun s => F s 1 j) (W t*F t 0 j) t)
    (u p f₀ f₁ : ℝ → ℂ) (h₀ : Continuous f₀) (h₁ : Continuous f₁)
    (hu : ∀ t, HasDerivAt u (Complex.I*((a t:ℂ)*p t-frozenAxialPhase*u t+f₁ t)) t)
    (hp : ∀ t, HasDerivAt p (Complex.I*(-frozenAxialPhase*p t-(W t:ℂ)*u t+f₀ t)) t)
    (hu₁ : u 1 = u 0) (hp₁ : p 1 = p 0)
    (B : ℝ) (hB : 0 ≤ B) (hCoeff : ∀ t ∈ Icc (0:ℝ) 1, |a t| ≤ B ∧ |W t| ≤ B) :
    let L := Real.exp B
    let K := 2*L*(4*L^2*((L+Real.exp (-1))/frozenBoundaryGap)+L)
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i : Fin 2,
      ‖(![u t,p t]:Fin 2 → ℂ) i‖ ≤ Real.exp 1*K*(∫ v in (0:ℝ)..1, ‖f₀ v‖+‖f₁ v‖) := by
  intro L K
  let U (t : ℝ) := frozenBlochGauge t*u t
  let P (t : ℝ) := Complex.I*(frozenBlochGauge t*p t)
  let r (t : ℝ) := Complex.I*frozenBlochGauge t*f₁ t
  let s (t : ℝ) := -(frozenBlochGauge t*f₀ t)
  obtain ⟨hU,hP,hU₁,hP₁⟩ := frozen_source_forced_classical_gauge a W u p f₀ f₁ hu hp hu₁ hp₁
  have hGc : Continuous frozenBlochGauge := continuous_iff_continuousAt.mpr
    (fun t => (frozenBlochGauge_hasDerivAt t).continuousAt)
  have hr : Continuous r := (continuous_const.mul hGc).mul h₁
  have hs : Continuous s := (hGc.mul h₀).neg
  have hP' (t : ℝ) : HasDerivAt P ((W t:ℂ)*U t+s t) t := by
    simpa only [s,sub_eq_add_neg] using hP t
  have hR := frozenFlux_forced_Bloch_state_bound a W F hInitial hValue hFlux U P r s hr hs
    hU hP' hU₁ hP₁ B hB hCoeff
  have hK : 0 ≤ K := by dsimp only [K,L]; positivity [frozenBoundaryGap_pos]
  have hInt : (∫ v in (0:ℝ)..1, ‖r v‖+‖s v‖) ≤ ∫ v in (0:ℝ)..1, ‖f₀ v‖+‖f₁ v‖ := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((hr.norm.add hs.norm).intervalIntegrable _ _) ((h₀.norm.add h₁.norm).intervalIntegrable _ _)
    intro t ht
    simp only [r,s,norm_mul,Complex.norm_I,one_mul,norm_neg,norm_frozenBlochGauge,Pi.add_apply]
    rw [← mul_add,add_comm (‖f₁ t‖)]
    exact mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  intro t ht i
  have hState : ‖(![U t,P t]:Fin 2 → ℂ) i‖ = Real.exp (-t)*‖(![u t,p t]:Fin 2 → ℂ) i‖ := by
    fin_cases i
    · change ‖frozenBlochGauge t*u t‖ = Real.exp (-t)*‖u t‖
      rw [norm_mul,norm_frozenBlochGauge]
    · change ‖Complex.I*(frozenBlochGauge t*p t)‖ = Real.exp (-t)*‖p t‖
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,norm_frozenBlochGauge]
  have h := (hR t ht i).trans (mul_le_mul_of_nonneg_left hInt hK)
  rw [hState] at h
  have hUpper := mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hUpper
  let N := ∫ v in (0:ℝ)..1, ‖f₀ v‖+‖f₁ v‖
  have hN : 0 ≤ N := intervalIntegral.integral_nonneg zero_le_one
    (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
  calc
    _ ≤ Real.exp t*(K*N) := hUpper
    _ ≤ Real.exp 1*(K*N) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (mul_nonneg hK hN)
    _ = _ := by
      change Real.exp 1*(K*N) = Real.exp 1*K*N
      ring

end PeriodicAcoustic.Class18
