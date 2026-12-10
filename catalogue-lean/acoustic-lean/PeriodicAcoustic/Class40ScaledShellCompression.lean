import PeriodicAcoustic.Class40UniformShellCompression

/-! Compact intervals of positive transverse scales give a common high
energy threshold for the physical shell compression. -/

noncomputable section

open Filter Set
open scoped BigOperators Classical

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

private theorem upper_transverseQuadratic (C : Matrix (Fin 2) (Fin 2) ℝ) (x : TransversePhase) :
    transverseQuadratic C x ≤ (∑ i, ∑ j, |C i j|)*(x 0^2+x 1^2) := by
  have hprod (i j : Fin 2) : |x i*x j| ≤ x 0^2+x 1^2 := by
    rw [abs_mul]
    fin_cases i <;> fin_cases j
    · rw [← pow_two,sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · change |x 0| * |x 1| ≤ x 0^2+x 1^2
      nlinarith only [sq_nonneg (|x 0|-|x 1|),sq_abs (x 0),sq_abs (x 1),sq_nonneg (x 0),sq_nonneg (x 1)]
    · change |x 1| * |x 0| ≤ x 0^2+x 1^2
      nlinarith only [sq_nonneg (|x 0|-|x 1|),sq_abs (x 0),sq_abs (x 1),sq_nonneg (x 0),sq_nonneg (x 1)]
    · rw [← pow_two,sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
  unfold transverseQuadratic
  calc
    _ ≤ ∑ i, ∑ j, |C i j| * (x 0^2+x 1^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (le_abs_self _).trans ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _)))
    _ = _ := by simp_rw [← Finset.sum_mul]

private theorem transverseQuadratic_scale (C : Matrix (Fin 2) (Fin 2) ℝ)
    (R : ℝ) (x : TransversePhase) :
    transverseQuadratic (R • C) x = R*transverseQuadratic C x := by
  unfold transverseQuadratic
  simp only [Finset.mul_sum,Matrix.smul_apply,smul_eq_mul,mul_assoc]

/-- The same finite omitted matrix becomes uniformly small on an
appropriate phase for each high energy and every scale in a fixed
compact positive interval. -/
theorem eventually_exists_phase_omittedShellCompression_norm_lt_scaled_high_energy
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a R₀ R₁ L δ : ℝ} (ha : 0 < a) (hR₀ : 0 < R₀) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀ : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0) :
    ∀ᶠ E : ℝ in atTop, ∀ R ∈ Icc R₀ R₁, ∃ b ∈ transversePhaseBox (2*Real.pi),
      let χ := constantFiniteHopShellProjection (R • C) E L b 0 rows
      let K := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
      ‖χ.comp (K.comp χ)‖ < δ := by
  let M (R : Icc R₀ R₁) := (R:ℝ) • C
  let B := ∑ i, ∑ j, |C i j|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs (R : Icc R₀ R₁) (i j : Fin 2) : M R i j = M R j i := by
    simp only [M,Matrix.smul_apply,hCsym i j]
  have hlo (R : Icc R₀ R₁) (x : TransversePhase) :
      (R₀*a)*(x 0^2+x 1^2) ≤ transverseQuadratic (M R) x := by
    rw [transverseQuadratic_scale, mul_assoc]
    exact (mul_le_mul_of_nonneg_right R.property.1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hell x) (hR₀.le.trans R.property.1))
  have hhi (R : Icc R₀ R₁) (x : TransversePhase) :
      transverseQuadratic (M R) x ≤ (R₁*B)*(x 0^2+x 1^2) := by
    rw [transverseQuadratic_scale, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (upper_transverseQuadratic C x) (hR₀.le.trans R.property.1)).trans
      (mul_le_mul_of_nonneg_right R.property.2 (by positivity))
  have h := eventually_uniform_exists_phase_omittedShellCompression_norm_lt_high_energy
    M hs (mul_pos hR₀ ha) hL hδ hlo hhi N rows z d U hd hU hd₀ hU₀
  filter_upwards [h] with E hE
  intro R hR
  exact hE ⟨R,hR⟩

end PeriodicAcoustic.Class40
