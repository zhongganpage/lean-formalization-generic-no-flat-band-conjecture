import PeriodicAcoustic.Class24StretchedShiftDirection

/-! Along a retained sequence of Fourier shifts, the displacement is
bounded by the total original shift length. This upper bound contains
no inverse weakest-scale factor. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class24

def stretchedMomentumPath
    (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) (z : Fin 3 → ℂ)
    (step : ℕ → Phase) (m : ℕ) : Fin 3 → ℂ :=
  z - fun i => ((∑ k ∈ Finset.range m, stretchedTiltedMomentum h d β (step k) i : ℝ) : ℂ)

theorem stretchedMomentumPath_im
    (h : ℝ) (d : Phase) (β : Fin 2 → ℝ) (z : Fin 3 → ℂ)
    (step : ℕ → Phase) (m : ℕ) (i : Fin 3) :
    (stretchedMomentumPath h d β z step m i).im = (z i).im := by
  simp only [stretchedMomentumPath,Pi.sub_apply,Complex.sub_im,Complex.ofReal_im,sub_zero]

private theorem abs_phase_coordinate_le_euclideanLength (x : Phase) (i : Fin 3) :
    |x i| ≤ phaseEuclideanLength x := by
  apply (Real.le_sqrt (abs_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg (x j))).mpr
  rw [sq_abs]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem exists_stretchedMomentumPath_displacement_bound (β : Fin 2 → ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ (h δ : ℝ) (d : Phase),
      0 ≤ h → 0 < δ → (∀ i, δ ≤ d i) → (∀ i, d i ≤ 1) →
      ∀ (z : Fin 3 → ℂ) (step : ℕ → Phase) (m : ℕ),
        ‖stretchedMomentumPath h d β z step m-z‖ ≤
          h*C*(∑ k ∈ Finset.range m, phaseEuclideanLength (step k)) := by
  obtain ⟨C,hC,hComp⟩ := exists_stretchedTiltedMomentum_euclidean_comparison β
  refine ⟨C,hC,fun h δ d hh hδ hd hd₁ z step m => ?_⟩
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hLen (k : ℕ) : 0 ≤ phaseEuclideanLength (step k) := Real.sqrt_nonneg _
  have hNonneg : 0 ≤ h*C*(∑ k ∈ Finset.range m, phaseEuclideanLength (step k)) :=
    mul_nonneg (mul_nonneg hh hC₀) (Finset.sum_nonneg fun k _ => hLen k)
  apply (pi_norm_le_iff_of_nonneg hNonneg).mpr
  intro i
  simp only [stretchedMomentumPath,Pi.sub_apply,sub_sub_cancel_left,norm_neg,
    Complex.norm_real,Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  calc
    |stretchedTiltedMomentum h d β (step k) i| ≤ phaseEuclideanLength (stretchedTiltedMomentum h d β (step k)) :=
      abs_phase_coordinate_le_euclideanLength _ _
    _ = h*phaseEuclideanLength (stretchedTiltedMomentum 1 d β (step k)) := by
      rw [stretchedTiltedMomentum_eq_smul_unit_scale,phaseEuclideanLength_smul,abs_of_nonneg hh]
    _ ≤ h*(C*phaseEuclideanLength (step k)) :=
      mul_le_mul_of_nonneg_left (hComp δ d (step k) hδ hd hd₁).2 hh
    _ = _ := by ring

end PeriodicAcoustic.Class24
