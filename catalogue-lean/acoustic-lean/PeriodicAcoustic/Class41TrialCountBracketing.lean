import PeriodicAcoustic.Class41CutCircleBracketing
import PeriodicAcoustic.Class41VariationalCount

/-! Cut-circle comparison for variational trial counts. The lower and upper
subspaces are chosen independently, so no spectral basis is needed. -/

noncomputable section

open Module
open scoped BigOperators

namespace PeriodicAcoustic.Class41

/-- The quantitative comparison applies to the difference of maximal trial
dimensions, including a closed upper count and a strict lower count. Choose
the lower comparison energy strictly below the strict cutoff when forming
lower trials from closed Fourier mode sets. -/
theorem trialCount_sub_le_of_uniform_cutCircle_bracketing
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (lower upper : X → Prop) (hLowerBound : BddAbove (trialDimensions lower))
    {N k W B lo hi : ℝ}
    (hN : 1 ≤ N) (hk : 0 ≤ k) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hE : lo ≤ hi) (hWidth : hi-lo ≤ W/N)
    (vmin vmax : Fin (layeredCutCellCount N) → ℝ)
    (hOrder : ∀ i, vmin i ≤ vmax i)
    (hOsc : ∀ i, vmax i-vmin i ≤ B/(layeredCutCellCount N : ℝ)) :
    let J := layeredCutCellCount N
    let scale := k*N/(J:ℝ)
    let A := CutCircleCoefficientSpace scale (fun i => lo-vmax i)
    let Z := CutCircleCoefficientSpace scale (fun i => hi-vmin i)
    (∀ T : Submodule ℂ X, FiniteDimensional ℂ T → (∀ x ∈ T, x ≠ 0 → upper x) →
      ∃ cut : Submodule ℂ T, finrank ℂ T ≤ finrank ℂ cut+J ∧
        ∃ observe : cut →ₗ[ℂ] Z, Function.Injective observe) →
    (∃ cut : Submodule ℂ A, finrank ℂ A ≤ finrank ℂ cut+J ∧
      ∃ observe : cut →ₗ[ℂ] X, Function.Injective observe ∧
        ∀ x, x ≠ 0 → lower (observe x)) →
    ((trialCount upper-trialCount lower : ℕ):ℝ) ≤ (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) := by
  dsimp only
  intro hObserveUpper hObserveLower
  let J := layeredCutCellCount N
  let scale := k*N/(J:ℝ)
  let A := CutCircleCoefficientSpace scale (fun i => lo-vmax i)
  let Z := CutCircleCoefficientSpace scale (fun i => hi-vmin i)
  have hUpper : trialCount upper ≤ finrank ℂ Z+J := by
    apply trialCount_le_of_forall_finrank_le
    intro T hT hTrial
    have : FiniteDimensional ℂ T := hT
    obtain ⟨cut,hCut,observe,hObserve⟩ := hObserveUpper T hT hTrial
    exact hCut.trans (Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hObserve) J)
  have hLower : finrank ℂ A ≤ trialCount lower+J := by
    obtain ⟨cut,hCut,observe,hObserve,hTrial⟩ := hObserveLower
    have hRange : ∀ x ∈ observe.range, x ≠ 0 → lower x := by
      rintro x ⟨y,rfl⟩ hx
      exact hTrial y (fun hy => hx (by rw [hy,map_zero]))
    have hCount := finrank_le_trialCount lower hLowerBound observe.range hRange
    rw [← (LinearEquiv.ofInjective observe hObserve).finrank_eq] at hCount
    exact hCut.trans (Nat.add_le_add_right hCount J)
  have hA : finrank ℂ A = ∑ i, (cutCircleModes scale (lo-vmax i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hZ : finrank ℂ Z = ∑ i, (cutCircleModes scale (hi-vmin i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hupperR : (trialCount upper : ℝ) ≤
      (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+(J:ℝ) := by
    rw [hZ] at hUpper
    exact_mod_cast hUpper
  have hlowerR : (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ)) ≤
      (trialCount lower : ℝ)+(J:ℝ) := by
    rw [hA] at hLower
    exact_mod_cast hLower
  have hModeCount := cutCircleModes_uniform_mesh_count_le hN hk hW hB hE hWidth vmin vmax hOrder hOsc
  dsimp only at hModeCount
  change (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
    (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ))+
      (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) at hModeCount
  by_cases hOrderCounts : trialCount lower ≤ trialCount upper
  · rw [Nat.cast_sub hOrderCounts]
    linarith only [hupperR,hlowerR,hModeCount]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hOrderCounts),Nat.cast_zero]
    positivity

end PeriodicAcoustic.Class41
