import PeriodicAcoustic.Class36WindowStability

/-! A compact-window corollary in the finite Fourier moment of Class 36. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class36

open Class35 Class43

/-- A finite sum of axial harmonics with continuous transverse envelopes.
For conjugate-symmetric coefficients the underlying complex sum is real. -/
def axialHarmonicSum (S : Finset ℤ) (b : ℤ → TransverseCell → ℂ) (x : Cell) : ℝ :=
  ∑ j ∈ S, (b j (transversePoint x) * fourier j (x 0)).re

theorem axialHarmonicSum_continuous (S : Finset ℤ) (b : ℤ → TransverseCell → ℂ)
    (hb : ∀ j ∈ S, Continuous (b j)) : Continuous (axialHarmonicSum S b) := by
  have ht : Continuous transversePoint := continuous_pi fun i => continuous_apply i.succ
  apply continuous_finsetSum
  intro j hj
  exact Complex.continuous_re.comp (((hb j hj).comp ht).mul
    ((fourier j).continuous.comp (continuous_apply 0)))

/-- Supremum bounds on the finite signed coefficients control the
physical perturbation by the first Fourier moment. -/
theorem abs_axialHarmonicSum_le_firstMoment (S : Finset ℤ) (b : ℤ → TransverseCell → ℂ)
    (M : ℤ → ℝ) (hM : ∀ j ∈ S, ∀ y, ‖b j y‖ ≤ M j) (x : Cell) :
    |axialHarmonicSum S b x| ≤ ∑ j ∈ S, (1 + (j.natAbs : ℝ)) * M j := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hf : ‖fourier j (x 0)‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  have hMj := hM j hj (transversePoint x)
  calc
    |(b j (transversePoint x) * fourier j (x 0)).re| ≤
        ‖b j (transversePoint x) * fourier j (x 0)‖ := Complex.abs_re_le_norm _
    _ = ‖b j (transversePoint x)‖ := by rw [norm_mul, hf, mul_one]
    _ ≤ M j := hMj
    _ ≤ (1 + (j.natAbs : ℝ)) * M j :=
      le_mul_of_one_le_left ((norm_nonneg _).trans hMj) (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- One radius covers all finite sets of additional axial frequencies
on the selected compact window, including all tails supported at `|j| ≥ 2`. -/
theorem closedSlopeFirstHarmonic_noFlatOn_small_firstMoment
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hcontrast : ∀ y, 2 * ‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i * z j))
    (c : Fin 2 → ℝ) {ψ : Cell → ℝ} (hp : TransverseFunction ψ)
    (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (I : Set ℝ) (hI : IsCompact I) (homit : ∀ E ∈ I, ∃ b, ¬ TransversePresent G b E) :
    ∃ ε > 0, ∀ (S : Finset ℤ) (b : ℤ → TransverseCell → ℂ) (M : ℤ → ℝ),
      (∀ j ∈ S, Continuous (b j)) → (∀ j ∈ S, ∀ y, ‖b j y‖ ≤ M j) →
      (∑ j ∈ S, (1 + (j.natAbs : ℝ)) * M j) ≤ ε →
      NoFlatOn (closedSlopeField (fun x => firstHarmonicProfile a β x + axialHarmonicSum S b x)
        G c ψ) I := by
  obtain ⟨ε,hε,hstable⟩ := closedSlopeFirstHarmonic_noFlatOn_small_uniform_error
    a ha β hβ hcontrast G hG hGsym hGpos c hp hψ I hI homit
  refine ⟨ε,hε,fun S b M hb hM hmoment => ?_⟩
  exact hstable _ (axialHarmonicSum_continuous S b hb)
    (fun x => (abs_axialHarmonicSum_le_firstMoment S b M hM x).trans hmoment)

end PeriodicAcoustic.Class36
