import PeriodicAcoustic.Class66MatchedHeight

/-! The exact optimal stationary weight and an explicit strict
high-energy margin in the pointwise optical criterion. -/

noncomputable section

namespace PeriodicAcoustic.Class71

def opticalWeight {Y : Type*} (b ρ : Y → ℝ) (y : Y) : ℝ := b y/ρ y

/-- Any two individual weight bounds force the pointwise product
bound. No compactness of the parameter space is needed. -/
theorem opticalWeight_product_lower {Y : Type*} (b ρ w C : Y → ℝ)
    (hb : ∀ y, 0 < b y) (hρ : ∀ y, 0 < ρ y) (hw : ∀ y, 0 < w y)
    (M N : ℝ) (hM : ∀ y, w y*ρ y/b y ≤ M) (hN : ∀ y, (C y)^2/(w y*b y) ≤ N)
    (y : Y) : (C y)^2*ρ y/(b y)^2 ≤ M*N := by
  have h₁ : 0 ≤ w y*ρ y/b y := by
    exact div_nonneg (mul_nonneg (hw y).le (hρ y).le) (hb y).le
  have h₂ : 0 ≤ (C y)^2/(w y*b y) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (hw y).le (hb y).le)
  have hEq :
      (w y*ρ y/b y)*((C y)^2/(w y*b y)) = (C y)^2*ρ y/(b y)^2 := by
    field_simp [(hb y).ne',(hw y).ne']
  rw [← hEq]
  exact mul_le_mul (hM y) (hN y) h₂ (h₁.trans (hM y))

/-- This stationary weight makes the first factor one and leaves
exactly the pointwise bound in the second factor. -/
theorem opticalWeight_optimal_pointwise {Y : Type*} (b ρ C : Y → ℝ)
    (hb : ∀ y, 0 < b y) (hρ : ∀ y, 0 < ρ y) (y : Y) :
    0 < opticalWeight b ρ y ∧
      opticalWeight b ρ y*ρ y/b y = 1 ∧
      (C y)^2/(opticalWeight b ρ y*b y) = (C y)^2*ρ y/(b y)^2 := by
  refine ⟨div_pos (hb y) (hρ y), ?_, ?_⟩
  · unfold opticalWeight
    rw [div_mul_cancel₀ _ (hρ y).ne',div_self (hb y).ne']
  · unfold opticalWeight
    field_simp [(hb y).ne',(hρ y).ne']

private theorem sqrt_add_upper (E C : ℝ) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    Real.sqrt (E+C) ≤ Real.sqrt E+Real.sqrt C := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (add_nonneg hE hC),add_sq,Real.sq_sqrt hE,Real.sq_sqrt hC]
  nlinarith only [mul_nonneg (Real.sqrt_nonneg E) (Real.sqrt_nonneg C)]

/-- One explicit energy threshold absorbs a bounded residual and the
shift under the square root with a fixed positive leading margin. -/
theorem opticalEnergyCost_lt_supply (L T C₀ C₁ E : ℝ)
    (hL : 0 ≤ L) (hGap : L < T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hE : ((L*Real.sqrt C₀+C₁+1)/(T-L))^2 ≤ E) :
    L*Real.sqrt (E+C₀)+C₁ < T*Real.sqrt E := by
  let K := L*Real.sqrt C₀+C₁+1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hGap' : 0 < T-L := sub_pos.mpr hGap
  have hE₀ : 0 ≤ E := (sq_nonneg _).trans hE
  have hRoot : K/(T-L) ≤ Real.sqrt E :=
    (Real.le_sqrt (div_nonneg hK.le hGap'.le) hE₀).mpr hE
  have hMargin := (div_le_iff₀ hGap').mp hRoot
  have hC := mul_le_mul_of_nonneg_left (sqrt_add_upper E C₀ hE₀ hC₀) hL
  dsimp only [K] at hMargin
  nlinarith only [hMargin,hC]

/-- In this weighted comparison, a nonnegative mass satisfying the
kernel cost inequality above the threshold vanishes. -/
theorem opticalWeightedMass_eq_zero (L T C₀ C₁ E m : ℝ)
    (hL : 0 ≤ L) (hGap : L < T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hE : ((L*Real.sqrt C₀+C₁+1)/(T-L))^2 ≤ E) (hm : 0 ≤ m)
    (hKernel : T*Real.sqrt E*m ≤ (L*Real.sqrt (E+C₀)+C₁)*m) :
    m = 0 := by
  by_contra hn
  exact (not_lt_of_ge hKernel) (mul_lt_mul_of_pos_right
    (opticalEnergyCost_lt_supply L T C₀ C₁ E hL hGap hC₀ hC₁ hE) (lt_of_le_of_ne hm (Ne.symm hn)))

end PeriodicAcoustic.Class71
