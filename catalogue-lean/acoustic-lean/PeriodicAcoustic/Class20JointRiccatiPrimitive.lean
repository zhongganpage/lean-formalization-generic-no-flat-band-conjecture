import PeriodicAcoustic.Class20JointRiccatiMean
import PeriodicAcoustic.Class20PeriodicRiccatiGauge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The gauge primitive has a jointly holomorphic periodic
normalization on every complex parameter collar. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Periodic primitive with zero axial mean. -/
def jointRiccatiPrimitive (d : H) (r : H → ℂ) (x : H) : ℂ :=
  ∫ t in (0 : ℝ)..1, (t : ℂ)*(r (x+(t : ℂ) • d)-jointAxialMean d r x)

/-- Joint holomorphy of the periodic primitive. -/
theorem differentiableOn_jointRiccatiPrimitive [ProperSpace H] {U : Set H} (hU : IsOpen U)
    {d : H} (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hr : DifferentiableOn ℂ r U) :
    DifferentiableOn ℂ (jointRiccatiPrimitive d r) U := by
  let m := jointAxialMean d r
  have hm := differentiableOn_jointAxialMean hU hShift hr
  let E (p : H × ℝ) := p.1+(p.2 : ℂ) • d
  have hE : Continuous E := continuous_fst.add
    ((Complex.continuous_ofReal.comp continuous_snd).smul continuous_const)
  let F (x : H) (t : ℝ) := (t : ℂ)*(r (E (x,t))-m x)
  let D (x : H) (t : ℝ) := (t : ℂ) • (fderiv ℂ r (E (x,t))-fderiv ℂ m x)
  have hTm : MapsTo E (U ×ˢ (univ : Set ℝ)) U := fun p hp => hShift p.1 hp.1 p.2
  have hP : MapsTo (Prod.fst : H × ℝ → H) (U ×ˢ (univ : Set ℝ)) U := fun _ hp => hp.1
  have hTC : Continuous (fun p : H × ℝ => (p.2 : ℂ)) := Complex.continuous_ofReal.comp continuous_snd
  have hFC : ContinuousOn (Function.uncurry F) (U ×ˢ (univ : Set ℝ)) :=
    hTC.continuousOn.mul ((hr.continuousOn.comp hE.continuousOn hTm).sub
      (hm.continuousOn.comp continuous_fst.continuousOn hP))
  have hRC := continuousOn_fderiv_of_differentiableOn_complex hU hr
  have hMC := continuousOn_fderiv_of_differentiableOn_complex hU hm
  have hDC : ContinuousOn (Function.uncurry D) (U ×ˢ (univ : Set ℝ)) :=
    hTC.continuousOn.smul ((hRC.comp hE.continuousOn hTm).sub
      (hMC.comp continuous_fst.continuousOn hP))
  have hDiff (y : H) (hy : y ∈ U) (t : ℝ) :
      HasFDerivAt (fun z => F z t) (D y t) y := by
    have hr' := (hr.differentiableAt (hU.mem_nhds (hShift y hy t))).hasFDerivAt
    have hm' := (hm.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
    have ht := (hasFDerivAt_id (𝕜 := ℂ) y).add_const ((t : ℂ) • d)
    have hR : HasFDerivAt (fun z => r (z+(t : ℂ) • d))
        (fderiv ℂ r (y+(t : ℂ) • d)) y := by
      simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hr'.comp y ht
    have hProd := (hR.sub hm').const_smul (t : ℂ)
    simpa only [F,D,E,smul_eq_mul,Pi.sub_def,Pi.smul_def] using hProd
  intro x hx
  have hI := hasFDerivAt_parametricIntervalIntegral hU hFC hDC hDiff hx 0 1
  exact hI.differentiableAt.differentiableWithinAt

theorem jointRiccatiPrimitive_periodic {U : Set H} {d : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U)
    {r : H → ℂ} (hrP : ∀ x ∈ U, r (x+d) = r x)
    {x : H} (hx : x ∈ U) :
    jointRiccatiPrimitive d r (x+d) = jointRiccatiPrimitive d r x := by
  have hm := jointAxialMean_axialShift hShift hrP hx 1
  simp only [Complex.ofReal_one,one_smul] at hm
  unfold jointRiccatiPrimitive
  rw [hm]
  apply intervalIntegral.integral_congr
  intro t _
  have he : x+d+(t : ℂ) • d = (x+(t : ℂ) • d)+d := by abel
  change (t : ℂ)*(r (x+d+(t : ℂ) • d)-jointAxialMean d r x) =
    (t : ℂ)*(r (x+(t : ℂ) • d)-jointAxialMean d r x)
  rw [he,hrP _ (hShift x hx t)]

/-- Differentiation along the real axial direction gives exactly the
centered root. -/
theorem hasDerivAt_horizontal_jointRiccatiPrimitive {U : Set H} {d : H} {x : H}
    (hShift : ∀ x ∈ U, ∀ s : ℝ, x+(s : ℂ) • d ∈ U) (hx : x ∈ U)
    {r : H → ℂ} (hr : ContinuousOn r U) (hrP : ∀ x ∈ U, r (x+d) = r x) (s : ℝ) :
    HasDerivAt (fun t : ℝ => jointRiccatiPrimitive d r (x+(t : ℂ) • d))
      (r (x+(s : ℂ) • d)-jointAxialMean d r x) s := by
  let R (t : ℝ) := r (x+(t : ℂ) • d)
  let P := axialRiccatiPrimitive R
  have hR : Continuous R := hr.comp_continuous
    (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)) (fun t => hShift x hx t)
  have hRP : Function.Periodic R 1 := fun t => by
    change r (x+((t+1 : ℝ) : ℂ) • d) = r (x+(t : ℂ) • d)
    rw [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,← add_assoc]
    exact hrP _ (hShift x hx t)
  have hP : Function.Periodic P 1 := axialRiccatiPrimitive_periodic R hR hRP
  have hPC : Continuous P := continuous_iff_continuousAt.mpr
    (fun t => (axialRiccatiPrimitive_hasDerivAt R hR t).continuousAt)
  have hEq (j : ℝ) : jointRiccatiPrimitive d r (x+(j : ℂ) • d) = P j-axialRiccatiMean P := by
    have hAdd (t : ℝ) : x+(j : ℂ) • d+(t : ℂ) • d = x+((t+j : ℝ) : ℂ) • d := by
      simp only [Complex.ofReal_add,add_smul]
      abel
    have hMean : jointAxialMean d r (x+(j : ℂ) • d) = axialRiccatiMean R :=
      jointAxialMean_axialShift hShift hrP hx j
    unfold jointRiccatiPrimitive
    simp only [hAdd,hMean]
    change (∫ t in (0 : ℝ)..1, t • (R (t+j)-axialRiccatiMean R)) = _
    have hD (t : ℝ) : HasDerivAt (fun z => P (z+j)) (R (t+j)-axialRiccatiMean R) t :=
      (axialRiccatiPrimitive_hasDerivAt R hR (t+j)).comp_add_const t j
    have hCont : Continuous (fun t : ℝ => R (t+j)-axialRiccatiMean R) :=
      (hR.comp (continuous_id.add continuous_const)).sub continuous_const
    rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (u := fun (t : ℝ) => t) (v := fun t => P (t+j))
      (u' := fun _ => 1) (v' := fun t => R (t+j)-axialRiccatiMean R)
      (fun t _ => hasDerivAt_id t) (fun t _ => hD t) intervalIntegrable_const (hCont.intervalIntegrable 0 1)]
    simp only [one_smul,zero_smul,sub_zero,add_comm (1 : ℝ) j,hP j]
    congr 1
    rw [axialRiccatiMean,intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm (1 : ℝ) j] using hP.intervalIntegral_add_eq j 0
  rw [show (fun t : ℝ => jointRiccatiPrimitive d r (x+(t : ℂ) • d)) =
      (fun t => P t-axialRiccatiMean P) from funext hEq]
  exact (axialRiccatiPrimitive_hasDerivAt R hR s).sub_const _

end PeriodicAcoustic.Class20
