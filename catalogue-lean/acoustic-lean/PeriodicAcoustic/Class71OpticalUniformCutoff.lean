import PeriodicAcoustic.Class71WeightedOpticalBudget

/-! A common strict margin and common lower-order bounds give one
high-energy cutoff for the whole matched optical family. -/

noncomputable section

namespace PeriodicAcoustic.Class71

theorem opticalUniformEnergyCutoff {ι : Type*} (L T C₀ C₁ : ι → ℝ)
    (Lmax C₀max C₁max δ : ℝ) (hδ : 0 < δ)
    (hLmax : 0 ≤ Lmax) (hC₁max : 0 ≤ C₁max)
    (hL : ∀ i, 0 ≤ L i ∧ L i ≤ Lmax) (hC₀ : ∀ i, 0 ≤ C₀ i ∧ C₀ i ≤ C₀max)
    (hC₁ : ∀ i, 0 ≤ C₁ i ∧ C₁ i ≤ C₁max) (hGap : ∀ i, δ ≤ T i-L i) :
    let E₀ := ((Lmax*Real.sqrt C₀max+C₁max+1)/δ)^2
    0 ≤ E₀ ∧ ∀ i (E : ℝ), E₀ ≤ E → L i*Real.sqrt (E+C₀ i)+C₁ i < T i*Real.sqrt E := by
  dsimp only
  refine ⟨sq_nonneg _,fun i E hE => ?_⟩
  have hTi : 0 < T i-L i := hδ.trans_le (hGap i)
  have hNum : L i*Real.sqrt (C₀ i)+C₁ i+1 ≤ Lmax*Real.sqrt C₀max+C₁max+1 :=
    add_le_add (add_le_add
      (mul_le_mul (hL i).2 (Real.sqrt_le_sqrt (hC₀ i).2) (Real.sqrt_nonneg _) hLmax) (hC₁ i).2) le_rfl
  have hLi := (hL i).1
  have hC₁i := (hC₁ i).1
  have hN₀ : 0 ≤ L i*Real.sqrt (C₀ i)+C₁ i+1 := by positivity
  have hNmax : 0 ≤ Lmax*Real.sqrt C₀max+C₁max+1 := by positivity
  have hDiv : (L i*Real.sqrt (C₀ i)+C₁ i+1)/(T i-L i) ≤
      (Lmax*Real.sqrt C₀max+C₁max+1)/δ := by
    calc
      _ ≤ (Lmax*Real.sqrt C₀max+C₁max+1)/(T i-L i) := div_le_div_of_nonneg_right hNum hTi.le
      _ ≤ _ := div_le_div_of_nonneg_left hNmax hδ (hGap i)
  have hE' := ((sq_le_sq₀ (div_nonneg hN₀ hTi.le) (div_nonneg hNmax hδ.le)).2 hDiv).trans hE
  exact opticalEnergyCost_lt_supply (L i) (T i) (C₀ i) (C₁ i) E (hL i).1 (sub_pos.mp hTi)
    (hC₀ i).1 (hC₁ i).1 hE'

end PeriodicAcoustic.Class71

