import PeriodicAcoustic.Class70AnalyticGaugeSymbol
import PeriodicAcoustic.Class70PositiveStrip
import PeriodicAcoustic.Class70StripCompactBounds

/-! The actual analytic scalar symbol has a finite bound on a closed
inner strip at every fixed energy. -/

noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace PeriodicAcoustic.Class70

private theorem mem_coordinateStrip_lattice_add
    (w : Fin 3 → ℝ) (x : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hx : x ∈ coordinateStrip w) :
    x+(fun j => (n j : ℂ)) ∈ coordinateStrip w := by
  intro j
  simpa only [Pi.add_apply,Complex.add_im,Complex.intCast_im,add_zero] using hx j

private theorem holomorphicMomentum_lattice_add
    (F : (Fin 3 → ℂ) → ℂ) (w : Fin 3 → ℝ)
    (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      F (z+(fun j => (n j : ℂ))) = F z)
    (x : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hx : x ∈ coordinateStrip w) (i : Fin 3) :
    holomorphicMomentum i F (x+(fun j => (n j : ℂ))) = holomorphicMomentum i F x := by
  let c : Fin 3 → ℂ := fun j => (n j : ℂ)
  have hx' : x+c ∈ coordinateStrip w := mem_coordinateStrip_lattice_add w x n hx
  have hAdd : HasFDerivAt (fun y : Fin 3 → ℂ => y+c) (ContinuousLinearMap.id ℂ _) x := by
    simpa only [id_eq] using (hasFDerivAt_id (𝕜 := ℂ) x).add_const c
  have hd : HasFDerivAt (fun y : Fin 3 → ℂ => F (y+c)) (fderiv ℂ F (x+c)) x := by
    have h := ((hF _ hx').differentiableAt.hasFDerivAt).comp x hAdd
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using h
  have hNear : ∀ᶠ y in 𝓝 x, y ∈ coordinateStrip w := (isOpen_coordinateStrip w).mem_nhds hx
  have he : F =ᶠ[𝓝 x] fun y => F (y+c) := hNear.mono (fun y hy => (hPer y n hy).symm)
  have hEq : fderiv ℂ F x = fderiv ℂ F (x+c) := (hd.congr_of_eventuallyEq he).fderiv
  change -Complex.I * fderiv ℂ F (x+c) (Pi.single i 1) = -Complex.I * fderiv ℂ F x (Pi.single i 1)
  rw [hEq]

/-- For fixed energy the transported gauge term is holomorphic,
lattice-periodic and bounded on every strictly smaller closed strip. -/
theorem exists_stretchedGaugeAnalyticSymbol_strip_bound
    (q : (Fin 3 → ℂ) → ℂ) (B : (Fin 3 → ℂ) → Fin 3 → Fin 3 → ℂ) (E : ℝ)
    (w ρ : Fin 3 → ℝ) (hWidth : ∀ j, ρ j < w j)
    (hq : AnalyticOnNhd ℂ q (coordinateStrip w))
    (hRe : ∀ x ∈ coordinateStrip w, 0 < (q x).re)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun y => B y i j) (coordinateStrip w))
    (hqPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      q (z+(fun j => (n j : ℂ))) = q z)
    (hBPer : ∀ z (n : Fin 3 → ℤ), z ∈ coordinateStrip w →
      B (z+(fun j => (n j : ℂ))) = B z) :
    ∃ M > 0, ∀ z : Fin 3 → ℂ, (∀ j, |(z j).im| ≤ ρ j) →
      ‖stretchedGaugeAnalyticSymbol q B E z‖ ≤ M := by
  let f := analyticHalfDensity q
  let flux (i : Fin 3) (y : Fin 3 → ℂ) := ∑ j, B y i j*holomorphicMomentum j f y
  have hf := (analyticHalfDensity_analytic_nonzero q (coordinateStrip w) hq hRe).1
  have hfPer (x : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hx : x ∈ coordinateStrip w) :
      f (x+(fun j => (n j : ℂ))) = f x := by
    simp only [f,analyticHalfDensity,hqPer x n hx]
  have hFlux (i : Fin 3) : AnalyticOnNhd ℂ (flux i) (coordinateStrip w) := by
    intro x hx
    exact Finset.analyticAt_fun_sum _ fun j _ => (hB i j x hx).mul
      (analyticOnNhd_holomorphicMomentum j f (coordinateStrip w) hf x hx)
  have hFluxPer (i : Fin 3) (x : Fin 3 → ℂ) (n : Fin 3 → ℤ) (hx : x ∈ coordinateStrip w) :
      flux i (x+(fun j => (n j : ℂ))) = flux i x := by
    simp only [flux,hBPer x n hx,holomorphicMomentum_lattice_add f w hf hfPer x n hx]
  refine exists_norm_le_closed_coordinateStrip (stretchedGaugeAnalyticSymbol q B E) w ρ hWidth
    (fun x hx => (analyticOnNhd_stretchedGaugeAnalyticSymbol q B E _ hq hRe hB x hx).continuousAt.continuousWithinAt)
    (fun x n hx => ?_)
  change (-(E : ℂ))/(f (x+(fun j => (n j : ℂ))))^2 -
      (∑ i, holomorphicMomentum i (flux i) (x+(fun j => (n j : ℂ))))/(f (x+(fun j => (n j : ℂ)))) =
    (-(E : ℂ))/(f x)^2 - (∑ i, holomorphicMomentum i (flux i) x)/(f x)
  simp only [hfPer x n hx,holomorphicMomentum_lattice_add (flux _) w (hFlux _) (hFluxPer _) x n hx]

end PeriodicAcoustic.Class70
