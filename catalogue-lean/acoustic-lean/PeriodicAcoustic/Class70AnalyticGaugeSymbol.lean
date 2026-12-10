import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The scalar and fixed-energy correction after the stretched
normalization is holomorphic on a zero-free common strip. -/

noncomputable section

open Set
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def holomorphicMomentum (i : Fin 3) (f : (Fin 3 → ℂ) → ℂ) (x : Fin 3 → ℂ) : ℂ :=
  -Complex.I*fderiv ℂ f x (Pi.single i 1)

theorem analyticOnNhd_holomorphicMomentum (i : Fin 3) (f : (Fin 3 → ℂ) → ℂ)
    (U : Set (Fin 3 → ℂ)) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (holomorphicMomentum i f) U := by
  intro x hx
  have h := (ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin 3 → ℂ)).analyticAt (fderiv ℂ f x)
  exact analyticAt_const.mul (h.comp (f := fderiv ℂ f) (x := x) (hf.fderiv x hx))

def analyticHalfDensity (q : (Fin 3 → ℂ) → ℂ) (x : Fin 3 → ℂ) : ℂ :=
  q x ^ (1/2 : ℂ)

theorem analyticHalfDensity_analytic_nonzero (q : (Fin 3 → ℂ) → ℂ)
    (U : Set (Fin 3 → ℂ)) (hq : AnalyticOnNhd ℂ q U)
    (hRe : ∀ x ∈ U, 0 < (q x).re) :
    AnalyticOnNhd ℂ (analyticHalfDensity q) U ∧ ∀ x ∈ U, analyticHalfDensity q x ≠ 0 := by
  refine ⟨fun x hx => (hq x hx).cpow analyticAt_const
    (Complex.mem_slitPlane_iff.mpr (Or.inl (hRe x hx))),fun x hx => ?_⟩
  apply Complex.cpow_ne_zero_iff.mpr
  left
  intro hz
  have hp := hRe x hx
  rw [hz,Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

def stretchedGaugeAnalyticSymbol
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (x : Fin 3 → ℂ) : ℂ :=
  let f := analyticHalfDensity q
  let flux (i : Fin 3) (y : Fin 3 → ℂ) := ∑ j, B y i j*holomorphicMomentum j f y
  (-(E : ℂ))/(f x)^2-(∑ i, holomorphicMomentum i (flux i) x)/(f x)

theorem analyticOnNhd_stretchedGaugeAnalyticSymbol
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (U : Set (Fin 3 → ℂ)) (hq : AnalyticOnNhd ℂ q U)
    (hRe : ∀ x ∈ U, 0 < (q x).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun y => B y i j) U) :
    AnalyticOnNhd ℂ (stretchedGaugeAnalyticSymbol q B E) U := by
  let f := analyticHalfDensity q
  let flux (i : Fin 3) (y : Fin 3 → ℂ) := ∑ j, B y i j*holomorphicMomentum j f y
  obtain ⟨hf,hf₀⟩ := analyticHalfDensity_analytic_nonzero q U hq hRe
  have hFlux (i : Fin 3) : AnalyticOnNhd ℂ (flux i) U := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun j _ => (hB i j x hx).mul
      (analyticOnNhd_holomorphicMomentum j f U hf x hx)
  intro x hx
  have hd : AnalyticAt ℂ (fun y => ∑ i : Fin 3, holomorphicMomentum i (flux i) y) x :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticOnNhd_holomorphicMomentum i (flux i) U (hFlux i) x hx
  exact (analyticAt_const.div ((hf x hx).pow 2) (pow_ne_zero 2 (hf₀ x hx))).sub
    (hd.div (hf x hx) (hf₀ x hx))

end PeriodicAcoustic.Class70
