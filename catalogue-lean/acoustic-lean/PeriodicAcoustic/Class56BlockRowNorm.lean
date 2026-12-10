import PeriodicAcoustic.Class56BoundaryArithmetic

/-! Schur's row-and-column estimate for finite arrays of Hilbert
space operators, applied to the literal Class 56 majorants. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class56

section BlockOperators

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The operator matrix acting on the finite ℓ² sum of its input rows. -/
def blockRowOperator (B : ι → κ → X →L[ℂ] Y) :
    PiLp 2 (fun _ : κ => X) →L[ℂ] PiLp 2 (fun _ : ι => Y) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      ∑ j : κ, (B i j).comp (PiLp.proj 2 (fun _ : κ => X) j)))

omit [Fintype ι] in
theorem blockRowOperator_apply (B : ι → κ → X →L[ℂ] Y)
    (u : PiLp 2 (fun _ : κ => X)) (i : ι) :
    blockRowOperator B u i = ∑ j : κ, B i j (u j) := by
  simp [blockRowOperator]

/-- If the row and column sums of entry norm bounds are each at most M,
then the full operator on the finite ℓ² sum has norm at most M. -/
theorem norm_blockRowOperator_le (B : ι → κ → X →L[ℂ] Y) (a : ι → κ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j, ‖B i j‖ ≤ a i j)
    (hRow : ∀ i, ∑ j, a i j ≤ M) (hCol : ∀ j, ∑ i, a i j ≤ M) :
    ‖blockRowOperator B‖ ≤ M := by
  have ha i j : 0 ≤ a i j := (norm_nonneg _).trans (hB i j)
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  have hRowSq (i : ι) :
      ‖blockRowOperator B u i‖^2 ≤ M*(∑ j, a i j*‖u j‖^2) := by
    have hRowNorm : ‖blockRowOperator B u i‖ ≤ ∑ j, a i j*‖u j‖ := by
      rw [blockRowOperator_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact ((B i j).le_opNorm (u j)).trans (mul_le_mul_of_nonneg_right (hB i j) (norm_nonneg _))
    have hL (j : κ) : Real.sqrt (a i j) * (Real.sqrt (a i j)*‖u j‖) = a i j*‖u j‖ := by
      rw [← mul_assoc,Real.mul_self_sqrt (ha i j)]
    have hR (j : κ) : (Real.sqrt (a i j)*‖u j‖)^2 = a i j*‖u j‖^2 := by
      rw [mul_pow,Real.sq_sqrt (ha i j)]
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (a i j))
      (fun j => Real.sqrt (a i j)*‖u j‖)
    simp_rw [hL,hR,Real.sq_sqrt (ha i _)] at hCS
    calc
      _ ≤ (∑ j, a i j*‖u j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hRowNorm 2
      _ ≤ (∑ j, a i j)*(∑ j, a i j*‖u j‖^2) := hCS
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRow i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow,PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i, M*(∑ j, a i j*‖u j‖^2) := Finset.sum_le_sum fun i _ => hRowSq i
    _ = M*(∑ j, (∑ i, a i j)*‖u j‖^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ M*(∑ j, M*‖u j‖^2) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)) hM
    _ = _ := by rw [← Finset.mul_sum]; ring

end BlockOperators

theorem referenceRows_norm_lt_thirty {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : Fin 6 → Fin 10 → X →L[ℂ] Y)
    (h : ∀ i j, ‖B i j‖ ≤ (referenceRowEntryCap (sixRowLabel i) (tenRowLabel j) : ℝ)) :
    ‖blockRowOperator B‖ < 30 := by
  have hb : ‖blockRowOperator B‖ ≤ 2714/100 := by
    apply norm_blockRowOperator_le B _ (by norm_num) h
    · intro i
      have h : ((∑ j, referenceRowEntryCap (sixRowLabel i) (tenRowLabel j) : ℚ) : ℝ) ≤
          ((2714/100 : ℚ) : ℝ) := by
        exact_mod_cast (referenceRow_sums i).le.trans (referenceRowSumCap_le i)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using h
    · intro j
      have h : ((∑ i, referenceRowEntryCap (sixRowLabel i) (tenRowLabel j) : ℚ) : ℝ) ≤
          ((2714/100 : ℚ) : ℝ) := by
        exact_mod_cast (referenceColumn_sums j).le.trans (referenceColumnSumCap_le j)
      simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using h
  exact hb.trans_lt (by norm_num)

theorem omittedRows_norm_lt_twelveFifths {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : Fin 6 → Fin 6 → X →L[ℂ] X)
    (h : ∀ i j, ‖B i j‖ ≤ (omittedRowEntryCap (sixRowLabel i) (sixRowLabel j) : ℝ)) :
    ‖blockRowOperator B‖ < 12/5 := by
  have hb : ‖blockRowOperator B‖ ≤ (omittedRowSumCap : ℝ) := by
    apply norm_blockRowOperator_le B _ (by norm_num [omittedRowSumCap]) h
    · intro i
      exact_mod_cast (omittedRow_sums i).le
    · intro j
      exact_mod_cast (omittedColumn_sums j).le
  exact hb.trans_lt (by norm_num [omittedRowSumCap])

end PeriodicAcoustic.Class56
