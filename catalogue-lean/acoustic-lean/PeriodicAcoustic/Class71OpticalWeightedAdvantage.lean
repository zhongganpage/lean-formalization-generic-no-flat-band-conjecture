import PeriodicAcoustic.Class71WeightedOpticalBudget

/-! Increasing the stationary density away from the commutator support
leaves the weighted criterion unchanged while increasing the global one. -/

noncomputable section

namespace PeriodicAcoustic.Class71

theorem opticalWeightBudget_unchanged_off_support {Y : Type*} (B ρ C q : Y → ℝ)
    (hSupport : ∀ y, C y ≠ 0 → q y = 0) (L : ℝ) (y : Y) :
    (C y)^2*(ρ y+L*q y)/(B y)^2 = (C y)^2*ρ y/(B y)^2 := by
  by_cases h : C y = 0
  · simp [h]
  · rw [hSupport y h,mul_zero,add_zero]

/-- A positive contribution away from the commutator support makes
the unweighted global bound arbitrarily large while preserving every
pointwise weighted cost. -/
theorem exists_opticalUnweightedCost_ge_of_off_support
    {Y : Type*} (B ρ C q : Y → ℝ) (hρ : ∀ y, 0 < ρ y) (hq : ∀ y, 0 ≤ q y)
    (hSupport : ∀ y, C y ≠ 0 → q y = 0)
    (y₀ y₁ : Y) (h₀ : 0 < q y₀) (h₁ : 0 < C y₁)
    (d M : ℝ) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ y, 0 < ρ y+L*q y) ∧
      (∀ y, (C y)^2*(ρ y+L*q y)/(B y)^2 = (C y)^2*ρ y/(B y)^2) ∧
      ∀ Cmax ρmax : ℝ, (∀ y, C y ≤ Cmax) → (∀ y, ρ y+L*q y ≤ ρmax) →
        M ≤ d*Cmax*Real.sqrt ρmax := by
  let k := M/(d*C y₁)
  have hp : 0 < d*C y₁ := mul_pos hd h₁
  have hk : 0 ≤ k := div_nonneg hM hp.le
  let L := k^2/q y₀
  have hL : 0 ≤ L := div_nonneg (sq_nonneg _) h₀.le
  refine ⟨L,hL,fun y => add_pos_of_pos_of_nonneg (hρ y) (mul_nonneg hL (hq y)),
    opticalWeightBudget_unchanged_off_support B ρ C q hSupport L,?_⟩
  intro Cmax ρmax hCmax hρmax
  have hρBound : k^2 ≤ ρmax := by
    have h := hρmax y₀
    change ρ y₀ + (k^2/q y₀)*q y₀ ≤ ρmax at h
    rw [div_mul_cancel₀ _ h₀.ne'] at h
    exact (le_add_of_nonneg_left (hρ y₀).le).trans h
  have hRoot : k ≤ Real.sqrt ρmax :=
    (Real.le_sqrt hk ((sq_nonneg _).trans hρBound)).mpr hρBound
  have hEq : d*C y₁*k = M := by
    dsimp only [k]
    rw [mul_div_cancel₀ _ hp.ne']
  calc
    M = d*C y₁*k := hEq.symm
    _ ≤ d*Cmax*Real.sqrt ρmax :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hCmax y₁) hd.le) hRoot hk
        (mul_nonneg hd.le (h₁.le.trans (hCmax y₁)))

end PeriodicAcoustic.Class71

