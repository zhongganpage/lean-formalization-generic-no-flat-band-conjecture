import PeriodicAcoustic.R088MomentRigidity
import PeriodicAcoustic.R088FrozenRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Order.Interval.Set.Infinite

/-! A common mean on a nonturning frozen branch determines each tone square. -/

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace PeriodicAcoustic.R088

private theorem frozenRoot_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    (A D x : ℂ) (r : ℂ → ℂ) (z : ℂ) (hz : z ∈ U) (hr : r z ≠ 0)
    (ha : AnalyticAt ℂ r z) (hroot : ∀ w ∈ U, (r w)^2 = -(A*x^2+D*w^2)) :
    HasDerivAt r (-D*z/r z) z := by
  have h := ha.differentiableAt.hasDerivAt
  have hpow (v : ℂ) : HasDerivAt (fun w : ℂ => w^2) (2*v) v := by
    simpa only [show 2-1 = (1 : ℕ) by decide, pow_one, Nat.cast_ofNat] using hasDerivAt_pow 2 v
  have hleft : HasDerivAt (fun w => (r w)^2) (2*r z*deriv r z) z := by
    exact (hpow (r z)).comp z h
  have hright : HasDerivAt (fun w => -(A*x^2+D*w^2)) (-2*D*z) z := by
    rw [show -2*D*z = -(D*(2*z)) by ring]
    exact (((hpow z).const_mul D).const_add (A*x^2)).neg
  have heq : (fun w => (r w)^2) =ᶠ[𝓝 z] (fun w => -(A*x^2+D*w^2)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hroot w hw
  have hv := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  have hvalue : deriv r z = -D*z/r z := by
    apply (eq_div_iff hr).mpr
    linear_combination hv/2
  rwa [hvalue] at h

def frozenSlopeRatio (D κ : ℂ) (r : ℂ → ℂ) (z : ℂ) : ℂ :=
  κ*D*(z/r z)

theorem frozenSlopeRatio_hasDerivAt {U : Set ℂ} (hU : IsOpen U)
    (A D κ x : ℂ) (r : ℂ → ℂ) {z : ℂ} (hz : z ∈ U) (hr : r z ≠ 0)
    (ha : AnalyticAt ℂ r z) (hroot : ∀ w ∈ U, (r w)^2 = -(A*x^2+D*w^2)) :
    HasDerivAt (frozenSlopeRatio D κ r) (κ*D*(-A*x^2/(r z)^3)) z := by
  exact (root_ratio_derivative A D x r z hr (hroot z hz)
    (frozenRoot_hasDerivAt hU A D x r z hz hr ha hroot)).const_mul (κ*D)

theorem unsupported_homogeneous_mode_zero {U : Set ℂ} (hU : IsOpen U)
    (A D κ x n l : ℂ) (r f : ℂ → ℂ)
    (hA : A ≠ 0) (hD : D ≠ 0) (hκ : κ ≠ 0) (hx : x ≠ 0) (hmode : n ≠ 0 ∨ l ≠ 0)
    (hr : ∀ z ∈ U, r z ≠ 0) (ha : AnalyticOnNhd ℂ r U) (hf : ContinuousOn f U)
    (hroot : ∀ w ∈ U, (r w)^2 = -(A*x^2+D*w^2))
    (hhom : ∀ z ∈ U, modeDivisor (r z) κ (2*D*z) n l * f z = 0) :
    ∀ z ∈ U, f z = 0 := by
  intro z hz
  by_contra hnonzero
  have hfn : ∀ᶠ w in 𝓝 z, f w ≠ 0 :=
    ((hf z hz).continuousAt (hU.mem_nhds hz)).eventually_ne hnonzero
  have he : (fun w => n + frozenSlopeRatio D κ r w*l) =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [hU.mem_nhds hz,hfn] with w hw hfw
    have hdiv := (mul_eq_zero.mp (hhom w hw)).resolve_right hfw
    have hfac : modeDivisor (r w) κ (2*D*w) n l =
        (2*r w)*(n+frozenSlopeRatio D κ r w*l) := by
      unfold modeDivisor frozenSlopeRatio
      field_simp [hr w hw]
    rw [hfac] at hdiv
    exact (mul_eq_zero.mp hdiv).resolve_left (mul_ne_zero (by norm_num) (hr w hw))
  by_cases hl : l = 0
  · exact (hmode.resolve_right (fun h => h hl)) (by simpa only [hl, mul_zero, add_zero] using he.eq_of_nhds)
  · have hd := frozenSlopeRatio_hasDerivAt hU A D κ x r hz (hr z hz) (ha z hz) hroot
    have hn := (hd.mul_const l).const_add n
    have hp := (hn.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const z (0 : ℂ))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hκ hD)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero _ hx))
        (pow_ne_zero _ (hr z hz)))) hl hp

private theorem infinite_complex_open {S : Set ℂ} (hS : IsOpen S) (hn : S.Nonempty) :
    S.Infinite := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS s hs
  have hi : Function.Injective (fun t : ℝ => s+(t : ℂ)) :=
    fun _ _ h => Complex.ofReal_injective (add_left_cancel h)
  apply ((infinite_image_iff hi.injOn).mpr (Ioo_infinite hε)).mono
  rintro _ ⟨t, ht, rfl⟩
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht.1]
  exact ht.2

def frozenQuadraticMean {ι : Type*} [Fintype ι]
    (A D r κ e x : ℂ) (m a : ι → ℝ) : ℂ :=
  ∑ j, (quadraticMode A D r κ e x (m j) 1 ((a j : ℂ)/4) +
    quadraticMode A D r κ e x (m j) (-1) ((a j : ℂ)/4) +
    quadraticMode A D r κ e x (-(m j : ℂ)) 1 ((a j : ℂ)/4) +
    quadraticMode A D r κ e x (-(m j : ℂ)) (-1) ((a j : ℂ)/4))

theorem frozenQuadraticMean_factor {ι : Type*} [Fintype ι] (A D r κ e x : ℂ)
    (m a : ι → ℝ) (hr : r ≠ 0) (hm : ∀ j, m j ≠ 0) :
    frozenQuadraticMean A D r κ e x m a =
      (-D*A*κ^2*x^4/(8*r^2)) * ∑ j, (a j : ℂ)^2 * pairedResponse (m j) (κ*e/(2*r)) := by
  rw [frozenQuadraticMean,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [four_tone_mode_quadratic _ _ _ _ _ _ _ _ hr (Complex.ofReal_ne_zero.mpr (hm j))]
  exact mul_assoc _ _ _

theorem frozen_branch_stationary_tone_squares {ι : Type*} [Fintype ι]
    {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U) (hne : U.Nonempty)
    (A D κ x : ℂ) (r : ℂ → ℂ) (m a b : ι → ℝ)
    (hA : A ≠ 0) (hD : D ≠ 0) (hκ : κ ≠ 0) (hx : x ≠ 0)
    (hr : ∀ z ∈ U, r z ≠ 0) (ha : AnalyticOnNhd ℂ r U)
    (hroot : ∀ w ∈ U, (r w)^2 = -(A*x^2+D*w^2))
    (hm : ∀ j, 0 < m j) (hdistinct : Function.Injective m)
    (hregular : ∀ z ∈ U, ∀ j, (m j : ℂ)^2-(frozenSlopeRatio D κ r z)^2 ≠ 0)
    (hmean : ∀ z ∈ U, frozenQuadraticMean A D (r z) κ (2*D*z) x m a =
      frozenQuadraticMean A D (r z) κ (2*D*z) x m b) :
    ∀ j, (a j)^2 = (b j)^2 := by
  let ϱ := frozenSlopeRatio D κ r
  have hϱ : AnalyticOnNhd ℂ ϱ U := fun z hz =>
    analyticAt_const.mul (analyticAt_id.div (ha z hz) (hr z hz))
  have hnonconst : ¬∃ c : ℂ, ∀ z ∈ U, ϱ z = c := by
    rintro ⟨c, hc⟩
    obtain ⟨z,hz⟩ := hne
    have hd := frozenSlopeRatio_hasDerivAt hU A D κ x r hz (hr z hz) (ha z hz) hroot
    have he : (fun _ : ℂ => c) =ᶠ[𝓝 z] ϱ := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hc w hw).symm
    have ht := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const z c)
    exact mul_ne_zero (mul_ne_zero hκ hD)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero _ hx))
        (pow_ne_zero _ (hr z hz))) ht
  have hS : (ϱ '' U).Infinite := infinite_complex_open
    ((hϱ.is_constant_or_isOpen hconn).resolve_left hnonconst U Subset.rfl hU) (hne.image _)
  apply toneSquares_eq_of_equal_complete_mean m hm hdistinct a b hS
  · rintro _ ⟨z,hz,rfl⟩
    exact hregular z hz
  · rintro _ ⟨z,hz,rfl⟩
    have he := hmean z hz
    rw [frozenQuadraticMean_factor _ _ _ _ _ _ _ _ (hr z hz) (fun j => (hm j).ne'),
      frozenQuadraticMean_factor _ _ _ _ _ _ _ _ (hr z hz) (fun j => (hm j).ne')] at he
    have he' : κ*(2*D*z)/(2*r z) = ϱ z := by
      unfold ϱ frozenSlopeRatio
      field_simp [hr z hz]
    rw [he'] at he
    exact mul_left_cancel₀
      (div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hA) (pow_ne_zero _ hκ))
          (pow_ne_zero _ hx)) (mul_ne_zero (by norm_num) (pow_ne_zero _ (hr z hz)))) he

end PeriodicAcoustic.R088
