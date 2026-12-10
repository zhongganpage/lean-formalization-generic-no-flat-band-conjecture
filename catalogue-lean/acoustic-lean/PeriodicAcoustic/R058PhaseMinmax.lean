import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-! The exact square-root Lipschitz bound from the covariant form norm. -/

noncomputable section

namespace PeriodicAcoustic.NodalWinding

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Variational data for the ordered compact-resolvent levels. They are
indexed from zero, and the trial subspace for level `n` has dimension `n+1`. -/
structure FormMinmax (rq : V → ℝ) (eig : ℕ → ℝ) : Prop where
  upper : ∀ n (T : Submodule ℂ V), Module.finrank ℂ T = n + 1 →
    ∀ B : ℝ, (∀ v ∈ T, v ≠ 0 → rq v ≤ B) → eig n ≤ B
  optimal : ∀ n, ∃ T : Submodule ℂ V, Module.finrank ℂ T = n + 1 ∧
    ∀ v ∈ T, v ≠ 0 → rq v ≤ eig n

private theorem sqrt_level_le_of_form_norm
    {H : Type*} [NormedAddCommGroup H]
    (G₀ G₁ : V → H) (mass : V → ℝ) (hMass : ∀ u, u ≠ 0 → 0 < mass u)
    (C L : ℝ) (hL : 0 ≤ L)
    (hPert : ∀ u, ‖G₁ u - G₀ u‖ ≤ L * mass u)
    (eig₀ eig₁ : ℕ → ℝ) (n : ℕ) (h₀ : 0 ≤ eig₀ n + C)
    (hMin₀ : FormMinmax (fun u => (‖G₀ u‖ / mass u)^2 - C) eig₀)
    (hMin₁ : FormMinmax (fun u => (‖G₁ u‖ / mass u)^2 - C) eig₁) :
    Real.sqrt (eig₁ n + C) ≤ Real.sqrt (eig₀ n + C) + L := by
  obtain ⟨T, hDim, hOpt⟩ := hMin₀.optimal n
  have hB : 0 ≤ Real.sqrt (eig₀ n + C) + L := add_nonneg (Real.sqrt_nonneg _) hL
  have hBound : eig₁ n ≤ (Real.sqrt (eig₀ n + C) + L)^2 - C := by
    apply hMin₁.upper n T hDim
    intro u hu hne
    have hm := hMass u hne
    have hN := (norm_sub_norm_le (G₁ u) (G₀ u)).trans (hPert u)
    have hRatio : ‖G₁ u‖ / mass u ≤ ‖G₀ u‖ / mass u + L := by
      apply (div_le_iff₀ hm).mpr
      rw [add_mul, div_mul_cancel₀ _ hm.ne']
      linarith only [hN]
    have hOpt' := hOpt u hu hne
    change (‖G₀ u‖ / mass u)^2 - C ≤ eig₀ n at hOpt'
    have hR₀ : ‖G₀ u‖ / mass u ≤ Real.sqrt (eig₀ n + C) := by
      apply (sq_le_sq₀ (div_nonneg (norm_nonneg _) hm.le) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt h₀]
      linarith only [hOpt']
    have hR₁ := hRatio.trans (add_le_add hR₀ (le_rfl : L ≤ L))
    have hs := (sq_le_sq₀ (div_nonneg (norm_nonneg _) hm.le) hB).mpr hR₁
    exact sub_le_sub_right hs C
  have hS := Real.sqrt_le_sqrt (show eig₁ n + C ≤ (Real.sqrt (eig₀ n + C) + L)^2 by
    linarith only [hBound])
  simpa only [Real.sqrt_sq hB] using hS

/-- Min–max in both directions passes the same square-root bound from the
shifted physical form norms to each ordered energy level. -/
theorem sqrt_levels_lipschitz_of_form_norms
    {H : Type*} [NormedAddCommGroup H]
    (G₀ G₁ : V → H) (mass : V → ℝ) (hMass : ∀ u, u ≠ 0 → 0 < mass u)
    (C L : ℝ) (hL : 0 ≤ L) (hPert : ∀ u, ‖G₁ u - G₀ u‖ ≤ L * mass u)
    (eig₀ eig₁ : ℕ → ℝ) (n : ℕ) (h₀ : 0 ≤ eig₀ n + C) (h₁ : 0 ≤ eig₁ n + C)
    (hMin₀ : FormMinmax (fun u => (‖G₀ u‖ / mass u)^2 - C) eig₀)
    (hMin₁ : FormMinmax (fun u => (‖G₁ u‖ / mass u)^2 - C) eig₁) :
    |Real.sqrt (eig₁ n + C) - Real.sqrt (eig₀ n + C)| ≤ L := by
  apply abs_le.mpr
  have hp := sqrt_level_le_of_form_norm G₀ G₁ mass hMass C L hL hPert eig₀ eig₁ n h₀ hMin₀ hMin₁
  have hr (u : V) : ‖G₀ u - G₁ u‖ ≤ L * mass u := by
    rw [norm_sub_rev]
    exact hPert u
  have hq := sqrt_level_le_of_form_norm G₁ G₀ mass hMass C L hL hr eig₁ eig₀ n h₁ hMin₁ hMin₀
  constructor <;> linarith only [hp, hq]

/-- The exact quantitative nodal gap excludes the energy from the entire
shifted ordered spectrum. `phaseSize` is the Euclidean norm of the chosen
phase representative. -/
theorem omitted_of_nodal_sqrt_gap
    {H : Type*} [NormedAddCommGroup H]
    (G₀ G₁ : V → H) (mass : V → ℝ) (hMass : ∀ u, u ≠ 0 → 0 < mass u)
    (C Astar ρstar phaseSize E : ℝ) (hPhase : 0 ≤ phaseSize)
    (hPert : ∀ u, ‖G₁ u - G₀ u‖ ≤ phaseSize * Real.sqrt (Astar / ρstar) * mass u)
    (eig₀ eig₁ : ℕ → ℝ) (hEig₁ : Monotone eig₁)
    (h₀ : ∀ n, 0 ≤ eig₀ n + C) (h₁ : ∀ n, 0 ≤ eig₁ n + C)
    (hMin₀ : FormMinmax (fun u => (‖G₀ u‖ / mass u)^2 - C) eig₀)
    (hMin₁ : FormMinmax (fun u => (‖G₁ u‖ / mass u)^2 - C) eig₁)
    (m : ℕ) (hm : 0 < m) (hLow : eig₁ (m - 1) < E)
    (hGap : Real.sqrt (eig₀ m + C) - Real.sqrt (E + C) > phaseSize * Real.sqrt (Astar / ρstar)) :
    E ∉ Set.range eig₁ := by
  have hL : 0 ≤ phaseSize * Real.sqrt (Astar / ρstar) := mul_nonneg hPhase (Real.sqrt_nonneg _)
  have hDiff := sqrt_levels_lipschitz_of_form_norms G₀ G₁ mass hMass C _ hL hPert eig₀ eig₁ m
    (h₀ m) (h₁ m) hMin₀ hMin₁
  have hUp : E < eig₁ m := by
    by_contra! hbad
    have hs : Real.sqrt (eig₁ m + C) ≤ Real.sqrt (E + C) := Real.sqrt_le_sqrt (add_le_add hbad le_rfl)
    have hd := (abs_le.mp hDiff).1
    linarith only [hs, hd, hGap]
  rintro ⟨j, rfl⟩
  by_cases hj : j < m
  · exact (lt_of_le_of_lt (hEig₁ (by omega : j ≤ m - 1)) hLow).false
  · exact (lt_of_lt_of_le hUp (hEig₁ (by omega : m ≤ j))).false

end PeriodicAcoustic.NodalWinding
