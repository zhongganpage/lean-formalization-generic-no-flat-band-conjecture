import PeriodicAcoustic.R068RiccatiConcavity
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Exact translation of rotating quadratures and rigidity of constant calibration. -/

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace PeriodicAcoustic.Remark068

theorem riccatiExponent_of_translated_potential {σ : ℝ} (hσ : 0 < σ)
    {V r q : ℝ → ℝ} (hr : PositivePeriodicRiccati σ V r) (s : ℝ)
    (hq : PositivePeriodicRiccati σ (fun t => V (t+s)) q) :
    riccatiExponent q = riccatiExponent r := by
  have ht : PositivePeriodicRiccati σ (fun t => V (t+s)) (fun t => r (t+s)) := by
    refine ⟨fun t => hr.pos (t+s), fun t => ?_, fun t => ?_⟩
    · rw [show t+1+s = t+s+1 by ring, hr.periodic]
    · have ht := (hr.hasDeriv (t+s)).comp t ((hasDerivAt_id t).add_const s)
      simpa only [Function.comp_def, id_eq, mul_one] using ht
  have h := positivePeriodicRiccati_unique hσ hq ht
  rw [h, riccatiExponent, riccatiExponent, intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm 1 s] using hr.periodic.intervalIntegral_add_eq s 0

theorem quadrature_is_translation (x y : ℝ) :
    ∃ s : ℝ, ∀ t : ℝ, x*Real.cos (2*Real.pi*t) + y*Real.sin (2*Real.pi*t) =
      Real.sqrt (x^2+y^2) * Real.cos (2*Real.pi*(t+s)) := by
  let z : ℂ := ⟨x,y⟩
  have hzNorm : ‖z‖ = Real.sqrt (x^2+y^2) := by
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (x*x+y*y) = _
    congr 1
    ring
  by_cases hz : z = 0
  · have hx : x = 0 := congrArg Complex.re hz
    have hy : y = 0 := congrArg Complex.im hz
    exact ⟨0, by simp [hx,hy]⟩
  refine ⟨-Complex.arg z/(2*Real.pi), fun t => ?_⟩
  rw [← hzNorm, show 2*Real.pi*(t+ -Complex.arg z/(2*Real.pi)) =
      2*Real.pi*t - Complex.arg z by field_simp [Real.pi_ne_zero]; ring]
  rw [Real.cos_sub,Complex.cos_arg hz,Complex.sin_arg]
  change _ = ‖z‖ * (Real.cos (2*Real.pi*t) * (x/‖z‖) + Real.sin (2*Real.pi*t) * (y/‖z‖))
  field_simp [norm_ne_zero_iff.mpr hz]

/-- The exponent of a quadrature depends only on its Euclidean radius. -/
theorem riccatiExponent_rotating_quadrature {σ : ℝ} (hσ : 0 < σ) (g ε x y : ℝ)
    {p q : ℝ → ℝ}
    (hp : PositivePeriodicRiccati σ
      (fun t => g + Real.sqrt (x^2+y^2)*(ε*Real.cos (2*Real.pi*t))) p)
    (hq : PositivePeriodicRiccati σ
      (fun t => g + ε*(x*Real.cos (2*Real.pi*t) + y*Real.sin (2*Real.pi*t))) q) :
    riccatiExponent q = riccatiExponent p := by
  obtain ⟨s,hs⟩ := quadrature_is_translation x y
  have he : (fun t => g + ε*(x*Real.cos (2*Real.pi*t) + y*Real.sin (2*Real.pi*t))) =
      fun t => g + Real.sqrt (x^2+y^2)*(ε*Real.cos (2*Real.pi*(t+s))) := by
    funext t
    rw [hs t]
    ring
  rw [he] at hq
  exact riccatiExponent_of_translated_potential hσ hp s hq

private theorem strictAntiOn_of_even_strictConcaveOn {I : Set ℝ} {F : ℝ → ℝ}
    (hF : StrictConcaveOn ℝ I F) (hI : ∀ x ∈ I, -x ∈ I) (he : ∀ x ∈ I, F (-x) = F x) :
    StrictAntiOn F (I ∩ Ici 0) := by
  intro x hx y hy hxy
  have hypos : 0 < y := hx.2.trans_lt hxy
  let a := (y-x)/(2*y)
  let b := (y+x)/(2*y)
  have hden : 0 < 2*y := by positivity
  have ha : 0 < a := div_pos (sub_pos.mpr hxy) hden
  have hb : 0 < b := div_pos (add_pos_of_pos_of_nonneg hypos hx.2) hden
  have hab : a+b = 1 := by
    dsimp only [a,b]
    field_simp
    ring
  have hmix : a*(-y)+b*y = x := by
    dsimp only [a,b]
    field_simp
    ring
  have ht := hF.2 (hI y hy.1) hy.1 (show -y ≠ y by linarith) ha hb hab
  rw [he y hy.1] at ht
  change a*F y+b*F y < F (a*(-y)+b*y) at ht
  rwa [← add_mul,hab,one_mul,hmix] at ht

theorem riccatiExponent_radial_strictAntiOn {σ R : ℝ} (hσ : 0 < σ) (g ε : ℝ) (hε : ε ≠ 0)
    (r : ℝ → ℝ → ℝ)
    (hr : ∀ x ∈ Icc (-R) R, PositivePeriodicRiccati σ
      (fun t => g+x*(ε*Real.cos (2*Real.pi*t))) (r x)) :
    StrictAntiOn (fun x => riccatiExponent (r x)) (Icc 0 R) := by
  have hf : (fun t : ℝ => ε*Real.cos (2*Real.pi*t)) ≠ 0 := by
    intro h
    exact hε (by simpa using congrFun h 0)
  have hc := strictConcaveOn_riccatiExponent hσ (convex_Icc (-R) R) (fun _ => g) _ hf r hr
  have hs (x : ℝ) (hx : x ∈ Icc (-R) R) : -x ∈ Icc (-R) R :=
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩
  have he (x : ℝ) (hx : x ∈ Icc (-R) R) : riccatiExponent (r (-x)) = riccatiExponent (r x) := by
    have h := hr (-x) (hs x hx)
    have heq : (fun t : ℝ => g+x*(ε*Real.cos (2*Real.pi*(t+1/2)))) =
        fun t => g+(-x)*(ε*Real.cos (2*Real.pi*t)) := by
      funext t
      rw [show 2*Real.pi*(t+1/2) = 2*Real.pi*t+Real.pi by ring, Real.cos_add_pi]
      ring
    rw [← heq] at h
    exact riccatiExponent_of_translated_potential hσ (hr x hx) (1/2) h
  apply (strictAntiOn_of_even_strictConcaveOn hc hs he).mono
  intro x hx
  exact ⟨⟨by linarith only [hx.1,hx.2],hx.2⟩,hx.1⟩

/-- Strict radial monotonicity forces a constant squared radius on any
family whose rotating-quadrature exponent is calibrated to one value. -/
theorem norm_sq_constant_of_radial_calibration {X : Type*} [Nonempty X]
    (F : ℝ → ℝ) (R : ℝ) (hF : StrictAntiOn F (Icc 0 R)) (q₁ q₂ : X → ℝ)
    (hR : ∀ x, Real.sqrt (q₁ x^2+q₂ x^2) ≤ R) (value : ℝ)
    (h : ∀ x, F (Real.sqrt (q₁ x^2+q₂ x^2)) = value) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, q₁ x^2+q₂ x^2 = c^2 := by
  let x₀ : X := Classical.choice inferInstance
  let c := Real.sqrt (q₁ x₀^2+q₂ x₀^2)
  refine ⟨c,Real.sqrt_nonneg _, fun x => ?_⟩
  have hc : Real.sqrt (q₁ x^2+q₂ x^2) = c :=
    hF.injOn ⟨Real.sqrt_nonneg _, hR x⟩ ⟨Real.sqrt_nonneg _,hR x₀⟩ ((h x).trans (h x₀).symm)
  rw [← hc, Real.sq_sqrt (by positivity)]


end PeriodicAcoustic.Remark068
