import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The normalized optical coordinate for two positive periodic longitudinal
weights. Its lift fixes zero and commutes with every integer translation. -/

noncomputable section
open MeasureTheory Set Function
open scoped ContDiff
namespace PeriodicAcoustic

/-- A smooth coordinate on the real line with prescribed positive Jacobian,
compatible with the original unit period. -/
structure AxialOpticalChart (J : ℝ → ℝ) where
  map : ℝ ≃ₜ ℝ
  integral_eq : ∀ t : ℝ, map t = ∫ x in 0..t, J x
  deriv : ∀ t : ℝ, HasDerivAt map (J t) t
  forward_smooth : ContDiff ℝ ∞ (map : ℝ → ℝ)
  inverse_smooth : ContDiff ℝ ∞ (map.symm : ℝ → ℝ)
  forward_add_int : ∀ t : ℝ, ∀ n : ℤ, map (t+n) = map t+n
  inverse_add_int : ∀ t : ℝ, ∀ n : ℤ, map.symm (t+n) = map.symm t+n

theorem AxialOpticalChart.inverse_deriv {J : ℝ → ℝ} (c : AxialOpticalChart J)
    (y : ℝ) (h : J (c.map.symm y) ≠ 0) : HasDerivAt c.map.symm (J (c.map.symm y))⁻¹ y :=
  (c.deriv _).of_local_left_inverse c.map.symm.continuous.continuousAt h
    (Filter.Eventually.of_forall c.map.apply_symm_apply)

theorem AxialOpticalChart.map_zero {J : ℝ → ℝ} (c : AxialOpticalChart J) : c.map 0 = 0 := by
  simp [c.integral_eq]

theorem AxialOpticalChart.map_int {J : ℝ → ℝ} (c : AxialOpticalChart J) (n : ℤ) :
    c.map (n : ℝ) = n := by simpa only [zero_add,c.map_zero] using c.forward_add_int 0 n

/-- Integrating any positive smooth one-periodic Jacobian of mean one
produces a global degree-one diffeomorphism. Its primitive fixes every integer. -/
def axialChartOfMeanOne (J : ℝ → ℝ) (hJ : ContDiff ℝ ∞ J) (hpos : ∀ t, 0 < J t)
    (hper : Function.Periodic J 1) (hmean : (∫ t in (0:ℝ)..1, J t) = 1) : AxialOpticalChart J := by
  let F := fun t : ℝ => ∫ x in 0..t, J x
  have hInt (t s : ℝ) := hJ.continuous.intervalIntegrable t s (μ := volume)
  have hder (t : ℝ) : HasDerivAt F (J t) t :=
    intervalIntegral.integral_hasDerivAt_right (hInt 0 t)
      hJ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hJ.continuous.continuousAt
  have hdF : deriv F = J := funext fun t => (hder t).deriv
  have hF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hder t).differentiableAt, hdF ▸ hJ⟩
  have hadd (t : ℝ) (n : ℤ) : F (t+n) = F t+n := by
    have h := hper.intervalIntegral_add_zsmul_eq n t hInt
    have hunit := hper.intervalIntegral_add_eq t 0
    simp only [zero_add,hmean] at hunit
    simp only [hunit,zsmul_eq_mul, mul_one] at h
    change (∫ x in (0:ℝ)..t+n, J x) = (∫ x in (0:ℝ)..t, J x) + n
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 t) (hInt t (t+n)),h]
  have hint (n : ℤ) : F (n:ℝ) = n := by simpa [F] using hadd 0 n
  have hstrict : StrictMono F := strictMono_of_deriv_pos (by simpa only [hdF] using hpos)
  have hsurj : Surjective F := fun t => mem_range_of_exists_le_of_exists_ge hF.continuous
    ⟨(⌊t⌋:ℤ),by rw [hint]; exact Int.floor_le t⟩ ⟨(⌈t⌉:ℤ),by rw [hint]; exact Int.le_ceil t⟩
  let e := (hstrict.orderIsoOfSurjective F hsurj).toHomeomorph
  have hed (t : ℝ) : HasDerivAt e (J t) t := hder t
  have heq (t : ℝ) (n : ℤ) : e (t+n) = e t+n := hadd t n
  exact ⟨e,fun _ => rfl,hed,hF,e.contDiff_symm_deriv (fun t => (hpos t).ne') hed hF,
    heq,fun t n => e.injective (by rw [e.apply_symm_apply,heq,e.apply_symm_apply])⟩

def opticalLength (a c : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, Real.sqrt (c t / a t)

def opticalJacobian (a c : ℝ → ℝ) (t : ℝ) : ℝ := Real.sqrt (c t / a t) / opticalLength a c

theorem opticalLength_pos (a c : ℝ → ℝ) (ha : Continuous a) (hc : Continuous c)
    (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t) : 0 < opticalLength a c :=
  intervalIntegral.intervalIntegral_pos_of_pos ((hc.div ha (fun t => (hpa t).ne')).sqrt.intervalIntegrable _ _)
    (fun t => Real.sqrt_pos.mpr (div_pos (hpc t) (hpa t))) zero_lt_one

theorem opticalJacobian_pos (a c : ℝ → ℝ) (ha : Continuous a) (hc : Continuous c)
    (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t) (t : ℝ) : 0 < opticalJacobian a c t :=
  div_pos (Real.sqrt_pos.mpr (div_pos (hpc t) (hpa t))) (opticalLength_pos a c ha hc hpa hpc)

theorem opticalJacobian_smooth (a c : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t) : ContDiff ℝ ∞ (opticalJacobian a c) :=
  ((hc.div ha (fun t => (hpa t).ne')).sqrt (fun t => (div_pos (hpc t) (hpa t)).ne')).div
    contDiff_const (fun _ => (opticalLength_pos a c ha.continuous hc.continuous hpa hpc).ne')

theorem opticalJacobian_periodic (a c : ℝ → ℝ) (ha : Function.Periodic a 1) (hc : Function.Periodic c 1) :
    Function.Periodic (opticalJacobian a c) 1 := by
  intro t
  simp only [opticalJacobian,ha t,hc t]

theorem opticalJacobian_mean_one (a c : ℝ → ℝ) (ha : Continuous a) (hc : Continuous c)
    (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t) : (∫ x in (0:ℝ)..1, opticalJacobian a c x) = 1 := by
  simp only [opticalJacobian,intervalIntegral.integral_div]
  exact div_self (opticalLength_pos a c ha hc hpa hpc).ne'

def axialOpticalChart (a c : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (hpa : ∀ t, 0 < a t) (hpc : ∀ t, 0 < c t) (haper : Function.Periodic a 1) (hcper : Function.Periodic c 1) :
    AxialOpticalChart (opticalJacobian a c) :=
  axialChartOfMeanOne _ (opticalJacobian_smooth a c ha hc hpa hpc)
    (opticalJacobian_pos a c ha.continuous hc.continuous hpa hpc) (opticalJacobian_periodic a c haper hcper)
    (opticalJacobian_mean_one a c ha.continuous hc.continuous hpa hpc)

theorem opticalJacobian_balance (a c : ℝ → ℝ) (t : ℝ) (ha : 0 < a t) (hc : 0 < c t) :
    a t * opticalJacobian a c t ^ 2 = c t / opticalLength a c ^ 2 := by
  rw [opticalJacobian, div_pow, Real.sq_sqrt (div_pos hc ha).le, ← mul_div_assoc, mul_div_cancel₀ _ ha.ne']

end PeriodicAcoustic
