import PeriodicAcoustic.Class69ModalExtraction
import PeriodicAcoustic.Class41CircleGaugedRestriction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Fourier weak momentum in a scalar axial channel yields the
continuous states and genuine real-line derivative needed for Floquet. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace Interval

namespace PeriodicAcoustic.Class69

open Class41

attribute [local instance] circleHaarMeasureSpace

def AxialWeakMomentum (u d : AxialCircleL2) : Prop :=
  ∀ n : ℤ, fourierCoeff d n = ((2*Real.pi*(n:ℝ):ℝ):ℂ)*fourierCoeff u n

theorem axialWeakMomentum_exists_continuous {u d : AxialCircleL2} (h : AxialWeakMomentum u d) :
    ∃ U : C(UnitAddCircle,ℂ), ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = u := by
  have hm : Summable (fun n : ℤ => ‖((2*Real.pi*(n:ℝ)+0:ℝ):ℂ)*fourierCoeff u n‖^2) := by
    apply (hasSum_sq_fourierCoeff d).summable.congr
    intro n
    rw [add_zero, h n]
  obtain ⟨U,hU,_⟩ := exists_continuous_circleFourier_repr_of_weighted_sq u
    (summable_circleFourier_weighted_sq_of_shiftedMomentum 0 _ (hasSum_sq_fourierCoeff u).summable hm)
  exact ⟨U,hU⟩

private theorem intervalIntegral_continuous_repr
    (V : C(UnitAddCircle,ℂ)) (v : AxialCircleL2)
    (hv : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ V = v)
    {a c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (hac : a ≤ c) :
    (∫ t in a..c, v (t:UnitAddCircle)) = ∫ t in a..c, V (t:UnitAddCircle) := by
  let J := circleFourier_segmentIntegralCLM a c (fun _ => (1:ℂ)) continuous_const (M := 1) (fun _ => by simp)
  have hL := circleFourier_segmentIntegralCLM_apply a c (fun _ => (1:ℂ)) continuous_const
    (M := 1) (fun _ => by simp) ha hc hac v
  have hR := circleFourier_segmentIntegralCLM_apply_continuous a c (fun _ => (1:ℂ)) continuous_const
    (M := 1) (fun _ => by simp) ha hc hac V
  change J v = _ at hL
  change J (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ V) = _ at hR
  rw [hv] at hR
  simpa only [one_mul] using hL.symm.trans hR

/-- An actual continuous representative of a weak circle derivative
gives the classical derivative of the periodic value lift. -/
theorem axialWeakMomentum_hasDerivAt {u d : AxialCircleL2} (h : AxialWeakMomentum u d)
    (U D : C(UnitAddCircle,ℂ))
    (hU : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ U = u)
    (hD : ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ D = d)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ => U (s:UnitAddCircle))
      (Complex.I*D (t:UnitAddCircle)) t := by
  let g := fun s : ℝ => D (s:UnitAddCircle)
  have hg : Continuous g := D.continuous.comp (AddCircle.continuous_mk' 1)
  have hper : Function.Periodic g 1 := by
    intro s
    change D ((s+1:ℝ):UnitAddCircle) = D (s:UnitAddCircle)
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hSeg (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
      U (c:UnitAddCircle) = U (0:UnitAddCircle)+Complex.I*(∫ s in (0:ℝ)..c, g s) := by
    rcases hc0.eq_or_lt with heq | hp
    · subst c
      simp
    · have h' := circleFourier_gauged_interval_boundary 0 u d U hU
        (fun n => by simpa only [add_zero] using h n) (a := 0) (c := c) le_rfl hc1 hp 0
      have hInt := intervalIntegral_continuous_repr D d hD (a:=0) (c:=c) le_rfl hc1 hp.le
      dsimp only at h'
      simp only [Int.neg_zero,fourier_zero,circleLocalGauge,Complex.ofReal_zero,mul_zero,zero_mul,
        Complex.exp_zero,one_mul,Int.cast_zero,zero_div,sub_zero] at h'
      rw [hInt] at h'
      change Complex.I*(∫ s in (0:ℝ)..c, g s) = U (c:UnitAddCircle)-U (0:UnitAddCircle) at h'
      exact (eq_add_of_sub_eq h'.symm).trans (add_comm _ _)
  have hMean : (∫ s in (0:ℝ)..1, g s) = 0 := by
    have h1 := hSeg 1 zero_le_one le_rfl
    rw [AddCircle.coe_period] at h1
    have h' : Complex.I*(∫ s in (0:ℝ)..1, g s) = 0 := by
      exact add_left_cancel (h1.symm.trans (add_zero _).symm)
    exact (mul_eq_zero.mp h').resolve_left Complex.I_ne_zero
  let P (s : ℝ) := U (0:UnitAddCircle)+Complex.I*(∫ r in (0:ℝ)..s, g r)
  have hPeriod : Function.Periodic P 1 := by
    intro s
    dsimp only [P]
    rw [hper.intervalIntegral_add_eq_add 0 s (fun a c => hg.intervalIntegrable a c),zero_add,hMean,add_zero]
  have hEq (s : ℝ) : U (s:UnitAddCircle) = P s := by
    have hLift (r : ℝ) : hPeriod.lift (r:UnitAddCircle) = P r := Function.Periodic.lift_coe _ _
    obtain ⟨r,hr,he⟩ := AddCircle.eq_coe_Ico (s:UnitAddCircle)
    rw [← hLift s,← he,hLift]
    exact hSeg r hr.1 hr.2.le
  rw [show (fun s : ℝ => U (s:UnitAddCircle)) = P from funext hEq]
  have hDeriv := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact (hDeriv.const_mul Complex.I).const_add (U (0:UnitAddCircle))

end PeriodicAcoustic.Class69
