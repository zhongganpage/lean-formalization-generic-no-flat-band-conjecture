import PeriodicAcoustic.Class41NodalBracketing
import PeriodicAcoustic.Class41SemiclassicalCount
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! The actual Fourier coordinate spaces used in nodal bracketing,
and the resulting quantitative abstract spectral-window bound. -/

noncomputable section

open Module
open scoped BigOperators

namespace PeriodicAcoustic.Class41

/-- A finite list of Fourier coefficients for each cut interval. -/
abbrev CutCircleCoefficientSpace {J : ℕ} (scale : ℝ) (cutoff : Fin J → ℝ) :=
  (i : Fin J) → cutCircleModes scale (cutoff i) → ℂ

theorem cutCircleCoefficientSpace_finrank {J : ℕ} (scale : ℝ) (cutoff : Fin J → ℝ) :
    finrank ℂ (CutCircleCoefficientSpace scale cutoff) =
      ∑ i, (cutCircleModes scale (cutoff i)).card := by
  change finrank ℂ ((i : Fin J) → cutCircleModes scale (cutoff i) → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Fintype.card_coe]

/-- A nonzero Fourier vector with all low coefficients zero has
strictly larger kinetic energy than its cutoff times its mass. -/
theorem cutCircle_energy_gt_of_low_coeff_zero {scale cutoff mass : ℝ} (hs : 0 < scale)
    (c : ℤ → ℂ) (hMass : HasSum (fun n => ‖c n‖^2) mass)
    (hEnergy : Summable (fun n : ℤ => ((n:ℝ)/scale)^2*‖c n‖^2))
    (hNonzero : ∃ n, c n ≠ 0)
    (hZero : ∀ n ∈ cutCircleModes scale cutoff, c n = 0) :
    cutoff*mass < ∑' n : ℤ, ((n:ℝ)/scale)^2*‖c n‖^2 := by
  have hpoint (n : ℤ) : cutoff*‖c n‖^2 ≤ ((n:ℝ)/scale)^2*‖c n‖^2 := by
    by_cases h : n ∈ cutCircleModes scale cutoff
    · simp only [hZero n h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
    · have hlt := lt_of_not_ge (fun h' => h ((mem_cutCircleModes_iff_div_sq hs n).mpr h'))
      exact mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)
  obtain ⟨n,hn⟩ := hNonzero
  have hout : n ∉ cutCircleModes scale cutoff := fun h => hn (hZero n h)
  have hlt := lt_of_not_ge (fun h' => hout ((mem_cutCircleModes_iff_div_sq hs n).mpr h'))
  have hstrict := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr hn))
  simpa only [tsum_mul_left,hMass.tsum_eq] using
    (hMass.summable.mul_left cutoff).tsum_lt_tsum (i := n) hpoint hstrict hEnergy

/-- A lower trial using only the closed comparison modes satisfies the
corresponding non-strict energy bound. -/
theorem cutCircle_energy_le_of_low_coeff_support {scale cutoff mass : ℝ} (hs : 0 < scale)
    (c : ℤ → ℂ) (hMass : HasSum (fun n => ‖c n‖^2) mass)
    (hEnergy : Summable (fun n : ℤ => ((n:ℝ)/scale)^2*‖c n‖^2))
    (hZero : ∀ n ∉ cutCircleModes scale cutoff, c n = 0) :
    (∑' n : ℤ, ((n:ℝ)/scale)^2*‖c n‖^2) ≤ cutoff*mass := by
  have hpoint (n : ℤ) : ((n:ℝ)/scale)^2*‖c n‖^2 ≤ cutoff*‖c n‖^2 := by
    by_cases h : n ∈ cutCircleModes scale cutoff
    · exact mul_le_mul_of_nonneg_right ((mem_cutCircleModes_iff_div_sq hs n).mp h) (sq_nonneg _)
    · simp only [hZero n h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,le_refl]
  simpa only [tsum_mul_left,hMass.tsum_eq] using
    Summable.tsum_le_tsum hpoint hEnergy (hMass.summable.mul_left cutoff)

/-- A closed lower comparison and upper comparison together yield the
uniform (N^{2/3}) bound on the dimension of the spectral window.
The actual interval restriction and gluing enter as two injective
maps after cutting at the nodes. -/
theorem finrank_window_le_of_uniform_cutCircle_bracketing
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (lower upper window : Submodule ℂ H)
    [FiniteDimensional ℂ lower] [FiniteDimensional ℂ window]
    [FiniteDimensional ℂ upper]
    (hLower : lower ≤ upper) (hWindow : window ≤ upper)
    (hDisjoint : Disjoint lower window)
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
    ∀ (upperCut : Submodule ℂ upper) (lowerCut : Submodule ℂ A),
      finrank ℂ upper ≤ finrank ℂ upperCut+J →
      finrank ℂ A ≤ finrank ℂ lowerCut+J →
      ∀ (upperObserve : upperCut →ₗ[ℂ] Z) (lowerObserve : lowerCut →ₗ[ℂ] lower),
        Function.Injective upperObserve → Function.Injective lowerObserve →
        (finrank ℂ window:ℝ) ≤ (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) := by
  dsimp only
  intro upperCut lowerCut hUpper hTrials upperObserve lowerObserve hUpperObserve hLowerObserve
  let J := layeredCutCellCount N
  let scale := k*N/(J:ℝ)
  let A := CutCircleCoefficientSpace scale (fun i => lo-vmax i)
  let Z := CutCircleCoefficientSpace scale (fun i => hi-vmin i)
  have hA : finrank ℂ A = ∑ i, (cutCircleModes scale (lo-vmax i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hZ : finrank ℂ Z = ∑ i, (cutCircleModes scale (hi-vmin i)).card :=
    cutCircleCoefficientSpace_finrank _ _
  have hdim : finrank ℂ window+finrank ℂ A ≤ finrank ℂ Z+J+J :=
    finrank_window_add_trials_le_of_bracketing lower upper window hLower hWindow hDisjoint
      upperCut lowerCut J J hUpper hTrials upperObserve hUpperObserve lowerObserve hLowerObserve
  rw [hA,hZ] at hdim
  have hdimR : (finrank ℂ window:ℝ)+
      (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ)) ≤
      (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+(J:ℝ)+(J:ℝ) := by
    exact_mod_cast hdim
  have hcount := cutCircleModes_uniform_mesh_count_le hN hk hW hB hE hWidth vmin vmax hOrder hOsc
  dsimp only at hcount
  change (∑ i, ((cutCircleModes scale (hi-vmin i)).card : ℝ))+2*(J:ℝ) ≤
    (∑ i, ((cutCircleModes scale (lo-vmax i)).card : ℝ))+
      (2*k*Real.sqrt (W+B)+8)*N ^ (2/3 : ℝ) at hcount
  linarith only [hdimR,hcount]

end PeriodicAcoustic.Class41
