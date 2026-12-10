import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

/-! The two scalar obstructions behind Remark 66. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PeriodicAcoustic.Remark066

private theorem periodic_eq_zero_of_integral_square {u : ℝ → ℝ}
    (hu : Continuous u) (hp : Function.Periodic u 1)
    (hz : (∫ x in (0:ℝ)..1, u x ^ 2) = 0) : u = 0 := by
  have hcell (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : u x = 0 := by
    by_contra hx₀
    have hf : ContinuousOn (fun x => u x ^ 2) (Icc (0:ℝ) 1) := (hu.pow 2).continuousOn
    have h := intervalIntegral.integral_pos zero_lt_one hf
      (fun x _ => sq_nonneg (u x)) ⟨x, hx, sq_pos_of_ne_zero hx₀⟩
    exact h.ne' hz
  funext x
  obtain ⟨y,hy,heq⟩ := Function.Periodic.exists_mem_Ico₀ hp zero_lt_one x
  exact heq.trans (hcell y ⟨hy.1,hy.2.le⟩)

/-- A real periodic Riccati solution on a zero-mean shell is zero, for either
sign of the derivative term and any real stiffness. -/
theorem mean_zero_periodic_riccati_obstruction {r r' V : ℝ → ℝ} {σ : ℝ}
    (hPeriodic : Function.Periodic r 1) (hr : ∀ t, HasDerivAt r (r' t) t)
    (hr' : Continuous r') (hV : ∀ t, r t^2+σ*r' t = V t)
    (hMean : (∫ t in (0:ℝ)..1, V t) = 0) : r = 0 ∧ V = 0 := by
  have hCont : Continuous r := continuous_iff_continuousAt.mpr fun t => (hr t).continuousAt
  have h' : (∫ t in (0:ℝ)..1, r' t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hr x)
      (hr'.intervalIntegrable _ _)]
    simpa using sub_eq_zero.mpr (hPeriodic 0)
  have hsq : (∫ t in (0:ℝ)..1, r t^2) = 0 := by
    rw [show V = fun t => r t^2+σ*r' t from funext fun t => (hV t).symm] at hMean
    change (∫ t in (0:ℝ)..1, r t^2+σ*r' t) = 0 at hMean
    have hI₀ : IntervalIntegrable (fun t => r t^2) volume 0 1 := (hCont.pow 2).intervalIntegrable _ _
    have hI₁ : IntervalIntegrable (fun t => σ*r' t) volume 0 1 := (hr'.const_mul σ).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hI₀ hI₁, intervalIntegral.integral_const_mul,
      h', mul_zero, add_zero] at hMean
    exact hMean
  have hr₀ := periodic_eq_zero_of_integral_square hCont hPeriodic hsq
  refine ⟨hr₀,funext fun t => ?_⟩
  have hder : r' t = 0 := by
    have h := (hr t).deriv
    rw [hr₀] at h
    simpa using h.symm
  have ht := (hV t).symm
  rw [hr₀,hder] at ht
  simpa using ht

/-- A differentiable minimum of affine functions has the slope of each
active affine function at the point of contact. -/
theorem stiffness_derivative_of_active_rayleigh_line {energy : ℝ → ℝ} {a p k speed : ℝ}
    (hDeriv : HasDerivAt energy speed a) (hActive : energy a = a*k+p)
    (hUpper : ∀ᶠ b in 𝓝 a, energy b ≤ b*k+p) : speed = k := by
  let f := fun b => energy b - (b*k+p)
  have hf : HasDerivAt f (speed-k) a := by
    have hline : HasDerivAt (fun b : ℝ => b*k+p) k a := by
      have h : HasDerivAt (fun b : ℝ => b*k+p) (1*k) a :=
        ((hasDerivAt_id a).mul_const k).add_const p
      exact h.congr_deriv (one_mul k)
    exact hDeriv.sub hline
  have hmax : IsLocalMax f a := by
    filter_upwards [hUpper] with b hb
    change energy b - (b*k+p) ≤ energy a - (a*k+p)
    linarith
  exact sub_eq_zero.mp (hmax.hasDerivAt_eq_zero hf)

private theorem periodic_deriv_of_differentiable {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hp : Function.Periodic u 1) :
    Function.Periodic (deriv u) 1 := by
  intro t
  have h : HasDerivAt (u ∘ (fun t : ℝ => t+1)) (deriv u (t+1)) t := by
    simpa only [id_eq,mul_one] using (hu (t+1)).hasDerivAt.comp t ((hasDerivAt_id t).add_const 1)
  have he : u ∘ (fun t : ℝ => t+1) = u := funext hp
  rw [he] at h
  exact h.deriv.symm

/-- A nonzero classical periodic eigenfunction for a nonconstant real
multiplication potential has strictly positive axial kinetic energy. -/
theorem periodic_eigenfunction_kinetic_positive {u V : ℝ → ℝ} {a e : ℝ}
    (hu : Differentiable ℝ u) (hCont : Continuous (deriv u))
    (hp : Function.Periodic u 1) (huNorm : (∫ t in (0:ℝ)..1, u t^2) = 1)
    (hEigen : ∀ t, -a * deriv (deriv u) t + V t * u t = e * u t)
    (hNonconst : ∃ x y, V x ≠ V y) : 0 < ∫ t in (0:ℝ)..1, (deriv u t)^2 := by
  have hNonneg : 0 ≤ ∫ t in (0:ℝ)..1, (deriv u t)^2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  by_contra! h₀
  have hZero := periodic_eq_zero_of_integral_square hCont (periodic_deriv_of_differentiable hu hp)
    (h₀.antisymm hNonneg)
  have hConst : u = fun _ => u 0 := by
    funext t
    exact is_const_of_deriv_eq_zero hu (fun x => congrFun hZero x) t 0
  have hu₀ : u 0 ≠ 0 := by
    intro hz
    have hn := huNorm
    rw [hConst] at hn
    rw [hz] at hn
    simp at hn
  have hv (t : ℝ) : V t = e := by
    have ht := hEigen t
    have hd : deriv (deriv u) t = 0 := by rw [hZero]; simp
    rw [hd, mul_zero, zero_add] at ht
    have heq : u t = u 0 := congrFun hConst t
    rw [heq] at ht
    exact mul_right_cancel₀ hu₀ ht
  obtain ⟨x,y,hxy⟩ := hNonconst
  exact hxy ((hv x).trans (hv y).symm)

/-- Strict Hellmann–Feynman slope for a differentiable periodic ground energy,
using only the Rayleigh bound from the ground state at the reference stiffness. -/
theorem periodic_ground_derivative_positive {u V energy : ℝ → ℝ} {a speed : ℝ}
    (hu : Differentiable ℝ u) (hCont : Continuous (deriv u))
    (hp : Function.Periodic u 1) (huNorm : (∫ t in (0:ℝ)..1, u t^2) = 1)
    (hEigen : ∀ t, -a * deriv (deriv u) t + V t * u t = energy a * u t)
    (hNonconst : ∃ x y, V x ≠ V y) (hDeriv : HasDerivAt energy speed a)
    (hActive : energy a = a*(∫ t in (0:ℝ)..1, (deriv u t)^2) + (∫ t in (0:ℝ)..1, V t*u t^2))
    (hUpper : ∀ᶠ b in 𝓝 a, energy b ≤
      b*(∫ t in (0:ℝ)..1, (deriv u t)^2) + (∫ t in (0:ℝ)..1, V t*u t^2)) :
    speed = (∫ t in (0:ℝ)..1, (deriv u t)^2) ∧ 0 < speed := by
  have heq := stiffness_derivative_of_active_rayleigh_line hDeriv hActive hUpper
  exact ⟨heq, heq ▸ periodic_eigenfunction_kinetic_positive hu hCont hp huNorm hEigen hNonconst⟩

/-- The two distinct stiffnesses already have different ground values by
Rayleigh comparison with the normalized state at the larger stiffness. -/
theorem periodic_ground_moves_with_axial_stiffness {u V energy : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hu : Differentiable ℝ u) (hCont : Continuous (deriv u))
    (hp : Function.Periodic u 1) (huNorm : (∫ t in (0:ℝ)..1, u t^2) = 1)
    (hEigen : ∀ t, -b * deriv (deriv u) t + V t * u t = energy b * u t)
    (hNonconst : ∃ x y, V x ≠ V y)
    (hActive : energy b = b*(∫ t in (0:ℝ)..1, (deriv u t)^2) + (∫ t in (0:ℝ)..1, V t*u t^2))
    (hUpper : energy a ≤ a*(∫ t in (0:ℝ)..1, (deriv u t)^2) + (∫ t in (0:ℝ)..1, V t*u t^2)) :
    energy a < energy b := by
  have hk := periodic_eigenfunction_kinetic_positive hu hCont hp huNorm hEigen hNonconst
  apply hUpper.trans_lt
  rw [hActive]
  linarith only [mul_lt_mul_of_pos_right hab hk]

end PeriodicAcoustic.Remark066
