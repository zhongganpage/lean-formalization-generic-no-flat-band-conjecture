import PeriodicAcoustic.Class70StretchedStrip

/-! A common analytic strip keeps the normalized stretched correction
of order d. The gauge-width comparison is recorded with its explicit
primitive derivative bounds. -/

noncomputable section

open Set Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

theorem analyticOnNhd_normalizedStretchedPerturbation_entry
    (α : (Fin 3 → ℂ) → ℂ) (J R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (d ν : ℝ) (u w : Fin 3 → ℝ)
    (hMap : MapsTo (inverseStretchedShear ψ d) (coordinateStrip u) (coordinateStrip w))
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) {t | |t.im| < u 0})
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hRe : ∀ x ∈ coordinateStrip w, 0 < (α x).re) (hν : 0 ≤ ν)
    (hJ : ∀ i j, AnalyticOnNhd ℂ (fun x => J x i j) (coordinateStrip w))
    (hR : ∀ i j, AnalyticOnNhd ℂ (fun x => R x i j) (coordinateStrip w))
    (i j : Fin 3) :
    AnalyticOnNhd ℂ (fun z => normalizedStretchedPerturbation α J R ψ d ν z i j)
      (coordinateStrip u) := by
  intro z hz
  let x := inverseStretchedShear ψ d z
  have hx : x ∈ coordinateStrip w := hMap hz
  let S := fun y => R y - (ν : ℂ) • Matrix.single (0 : Fin 3) (0 : Fin 3) (1 : ℂ)
  have hS (p q : Fin 3) : AnalyticAt ℂ (fun y => S y p q) x :=
    (hR p q x hx).sub analyticAt_const
  have hInv : AnalyticAt ℂ (fun y => (α y+(ν : ℂ))⁻¹) x := by
    have hp : 0 < (α x+(ν : ℂ)).re := by
      rw [Complex.add_re,Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg (hRe x hx) hν
    have hne : α x+(ν : ℂ) ≠ 0 := by
      intro h
      rw [h,Complex.zero_re] at hp
      exact (lt_irrefl 0) hp
    exact ((hα x hx).add analyticAt_const).inv hne
  have hP : AnalyticAt ℂ (fun y => (J y * S y * (J y).transpose) i j) x := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    apply Finset.analyticAt_fun_sum
    intro q _
    apply Finset.analyticAt_fun_sum
    intro p _
    exact ((hJ i p x hx).mul (hS p q)).mul (hJ j q x hx)
  exact (hInv.mul hP).comp (f := inverseStretchedShear ψ d) (x := z)
    (analyticOnNhd_inverseStretchedShear ψ d u hψ z hz)

/-- One pair of fixed strips works for all sufficiently small physical
stretches and all perturbations of size linear in the stretch. -/
theorem exists_analytic_normalizedStretchedPerturbation_linear_bound
    (α : (Fin 3 → ℂ) → ℂ) (J : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ)
    (ψ : Fin 2 → ℂ → ℂ) (P K m : ℝ) (hP : 0 ≤ P) (hK : 0 ≤ K) (hm : 0 < m)
    (u w : Fin 3 → ℝ) (h₀ : u 0 ≤ w 0) (hWidth : ∀ j : Fin 2, u j.succ < w j.succ)
    (hψ : ∀ i, AnalyticOnNhd ℂ (ψ i) {t | |t.im| < u 0})
    (hψBound : ∀ i t, |t.im| < u 0 → ‖ψ i t‖ ≤ P)
    (hα : AnalyticOnNhd ℂ α (coordinateStrip w))
    (hRe : ∀ x ∈ coordinateStrip w, m ≤ (α x).re)
    (hJ : ∀ i j, AnalyticOnNhd ℂ (fun x => J x i j) (coordinateStrip w))
    (hJBound : ∀ x ∈ coordinateStrip w, ∀ i j, ‖J x i j‖ ≤ K) :
    ∃ d₀ > 0, ∀ d ∈ Icc 0 d₀, ∀ ν ε c : ℝ, 0 ≤ ν → 0 ≤ ε → ν+ε ≤ c*d →
      ∀ R : (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ,
        (∀ i j, AnalyticOnNhd ℂ (fun x => R x i j) (coordinateStrip w)) →
        (∀ x ∈ coordinateStrip w, ∀ i j, ‖R x i j‖ ≤ ε) →
        ∀ i j,
        AnalyticOnNhd ℂ (fun z => normalizedStretchedPerturbation α J R ψ d ν z i j) (coordinateStrip u) ∧
        ∀ z ∈ coordinateStrip u, ‖normalizedStretchedPerturbation α J R ψ d ν z i j‖ ≤
          (9*K^2/m)*c*d := by
  obtain ⟨d₀,hd₀,hMap⟩ := exists_small_inverseStretchedShear_strip ψ P hP u w h₀ hWidth hψBound
  refine ⟨d₀,hd₀,fun d hd ν ε c hν hε hSmall R hR hRBound i j => ?_⟩
  refine ⟨analyticOnNhd_normalizedStretchedPerturbation_entry α J R ψ d ν u w
    (hMap d hd) hψ hα (fun x hx => hm.trans_le (hRe x hx)) hν hJ hR i j,?_⟩
  intro z hz
  have hx := hMap d hd hz
  exact (norm_normalizedStretchedPerturbation_entry_le α J R ψ d ν ε K m z hν hε hK hm
    (hRe _ hx) (hJBound _ hx) (hRBound _ hx) i j).trans
    ((mul_le_mul_of_nonneg_left hSmall (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end PeriodicAcoustic.Class70
