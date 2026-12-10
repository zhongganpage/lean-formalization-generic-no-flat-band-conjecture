import PeriodicAcoustic.Class60AxialCutoff
import PeriodicAcoustic.Class56BlockRowNorm

/-! An exact Class 60 localization identity and a uniform finite-band
Schur estimate for its axial error. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class60

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- The coefficient defect multiplies the original signed entry. -/
def axialLocalizationError (N : ℝ) (A : ℤ → ℤ → X →L[ℂ] X) (i j : ℤ) : X →L[ℂ] X :=
  (axialCutoffDefect N (i : ℝ) (j : ℝ) : ℂ) • A i j

def localizeAxialRows {F : Finset ℤ} (f : ℝ → ℝ) (u : PiLp 2 (fun _ : F => X)) :
    PiLp 2 (fun _ : F => X) :=
  WithLp.toLp 2 (fun i : F => (f (i.val : ℝ) : ℂ) • u i)

def axialQuadratic {F : Finset ℤ} (A : ℤ → ℤ → X →L[ℂ] X)
    (u : PiLp 2 (fun _ : F => X)) : ℝ :=
  (⟪u, Class56.blockRowOperator (fun i j : F => A i.val j.val) u⟫_ℂ).re

theorem localizeAxialRows_norm_sq {F : Finset ℤ} (N : ℝ)
    (u : PiLp 2 (fun _ : F => X)) :
    ‖localizeAxialRows (axialCutoffLow N) u‖ ^ 2 +
      ‖localizeAxialRows (axialCutoffHigh N) u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, localizeAxialRows, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_add_distrib,
    ← add_mul, axialCutoff_partition, one_mul]

private theorem axialQuadratic_eq_sum {F : Finset ℤ} (A : ℤ → ℤ → X →L[ℂ] X)
    (u : PiLp 2 (fun _ : F => X)) :
    axialQuadratic A u = ∑ i : F, ∑ j : F, (⟪u i, A i.val j.val (u j)⟫_ℂ).re := by
  simp only [axialQuadratic, PiLp.inner_apply, Class56.blockRowOperator_apply, inner_sum,
    Complex.re_sum]

/-- Class 60's exact localization identity on any finite axial section,
with arbitrary complex Hilbert-space transverse rows. -/
theorem axialQuadratic_localization {F : Finset ℤ} (N : ℝ)
    (A : ℤ → ℤ → X →L[ℂ] X) (u : PiLp 2 (fun _ : F => X)) :
    axialQuadratic A u =
      axialQuadratic A (localizeAxialRows (axialCutoffLow N) u) +
      axialQuadratic A (localizeAxialRows (axialCutoffHigh N) u) +
      axialQuadratic (axialLocalizationError N A) u := by
  simp only [axialQuadratic_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [localizeAxialRows, PiLp.toLp_apply, map_smul, axialLocalizationError,
    smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]
  rw [axialCutoffDefect_eq_sub_products]
  ring

/-- The pointwise error is zero on both constant parts of the cutoff and
has size `O(1 / N)` on the changing rows. Growth is required only for
entries incident to a row outside the central radius, so opposite-sign
crossings wholly inside the center are unrestricted. -/
theorem axialLocalizationError_norm_le {N W C : ℝ}
    (hN : 1 ≤ N) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (A : ℤ → ℤ → X →L[ℂ] X) (i j : ℤ) (hij : |(i : ℝ) - (j : ℝ)| ≤ W)
    (hgrowth : (N < |(i : ℝ)| ∨ N < |(j : ℝ)|) →
      ‖A i j‖ ≤ C * (1 + |(i : ℝ)| + |(j : ℝ)|)) :
    ‖axialLocalizationError N A i j‖ ≤ C * (5 + W) * Real.pi ^ 2 * W ^ 2 / (8 * N) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  by_cases hzero : axialCutoffDefect N (i : ℝ) (j : ℝ) = 0
  · simp only [axialLocalizationError, hzero, Complex.ofReal_zero, zero_smul, norm_zero]
    positivity
  have hout : N < |(i : ℝ)| ∨ N < |(j : ℝ)| := by
    by_contra! h
    exact hzero (axialCutoffDefect_eq_zero_of_inner hNpos h.1 h.2)
  have hin : |(i : ℝ)| < 2 * N ∨ |(j : ℝ)| < 2 * N := by
    by_contra! h
    exact hzero (axialCutoffDefect_eq_zero_of_outer hNpos h.1 h.2)
  have hi : |(i : ℝ)| ≤ |(i : ℝ) - (j : ℝ)| + |(j : ℝ)| := by
    simpa only [sub_add_cancel] using abs_add_le ((i : ℝ) - (j : ℝ)) (j : ℝ)
  have hj : |(j : ℝ)| ≤ |(i : ℝ) - (j : ℝ)| + |(i : ℝ)| := by
    simpa only [sub_add_cancel, abs_sub_comm (j : ℝ) (i : ℝ)]
      using abs_add_le ((j : ℝ) - (i : ℝ)) (i : ℝ)
  have hsum : 1 + |(i : ℝ)| + |(j : ℝ)| ≤ (5 + W) * N := by
    have hWN : W ≤ W * N := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hN hW
    rcases hin with hin | hin <;> nlinarith only [hi, hj, hij, hin, hN, hWN]
  have hsq : ((i : ℝ) - (j : ℝ)) ^ 2 ≤ W ^ 2 := by
    rw [← sq_abs ((i : ℝ) - (j : ℝ))]
    exact pow_le_pow_left₀ (abs_nonneg _) hij 2
  have hdefect := (axialCutoffDefect_le hNpos (i : ℝ) (j : ℝ)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi))
      (by positivity : 0 ≤ 8 * N ^ 2))
  simp only [axialLocalizationError, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (axialCutoffDefect_nonneg _ _ _)]
  calc
    _ ≤ (Real.pi ^ 2 * W ^ 2 / (8 * N ^ 2)) * (C * ((5 + W) * N)) :=
      mul_le_mul hdefect ((hgrowth hout).trans (mul_le_mul_of_nonneg_left hsum hC))
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp

private theorem sum_le_card_mul_of_band {F S : Finset ℤ} {K : ℝ} (hK : 0 ≤ K)
    (f : F → ℤ) (hf : Function.Injective f) (v : F → ℝ)
    (hv : ∀ i, v i ≤ if f i ∈ S then K else 0) :
    ∑ i, v i ≤ (S.card : ℝ) * K := by
  classical
  calc
    _ ≤ ∑ i : F, if f i ∈ S then K else 0 := Finset.sum_le_sum fun i _ => hv i
    _ = ∑ _i ∈ Finset.univ.filter (fun i : F => f i ∈ S), K := by
      rw [Finset.sum_filter]
    _ ≤ ∑ _i ∈ S, K := by
      apply Finset.sum_le_sum_of_injOn f hf.injOn
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro i hi
        exact le_rfl
      · intro i hi hn
        exact hK
    _ = _ := by simp

/-- The Schur bound has a constant independent of the section and of
the transverse phase. The only count is the number of axial shifts. -/
theorem axialLocalizationError_operator_norm_le (F S : Finset ℤ) {N W C : ℝ}
    (hN : 1 ≤ N) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hS : ∀ s ∈ S, |(s : ℝ)| ≤ W) (A : ℤ → ℤ → X →L[ℂ] X)
    (hband : ∀ i j, i - j ∉ S → A i j = 0)
    (hgrowth : ∀ i j : ℤ, (N < |(i : ℝ)| ∨ N < |(j : ℝ)|) →
      ‖A i j‖ ≤ C * (1 + |(i : ℝ)| + |(j : ℝ)|)) :
    ‖Class56.blockRowOperator (fun i j : F => axialLocalizationError N A i.val j.val)‖ ≤
      (S.card : ℝ) * (C * (5 + W) * Real.pi ^ 2 * W ^ 2 / (8 * N)) := by
  let K := C * (5 + W) * Real.pi ^ 2 * W ^ 2 / (8 * N)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let v (i j : F) : ℝ := if i.val - j.val ∈ S then K else 0
  apply Class56.norm_blockRowOperator_le _ v (mul_nonneg (by positivity) hK)
  · intro i j
    by_cases hij : i.val - j.val ∈ S
    · rw [show v i j = K from ite_eq_left hij]
      apply axialLocalizationError_norm_le hN hW hC
      · exact_mod_cast hS _ hij
      · exact hgrowth _ _
    · simp only [v, ite_eq_right hij, axialLocalizationError, hband _ _ hij, smul_zero, norm_zero, le_refl]
  · intro i
    apply sum_le_card_mul_of_band hK (fun j : F => i.val - j.val)
    · intro j k h
      change i.val - j.val = i.val - k.val at h
      exact Subtype.ext (by omega)
    · intro j
      exact le_rfl
  · intro j
    apply sum_le_card_mul_of_band hK (fun i : F => i.val - j.val)
    · intro i k h
      change i.val - j.val = k.val - j.val at h
      exact Subtype.ext (by omega)
    · intro i
      exact le_rfl

/-- The quadratic localization error is uniform in the finite axial
section and is bounded by a fixed constant times `‖u‖² / N`. -/
theorem axialLocalizationError_abs_quadratic_le (F S : Finset ℤ) {N W C : ℝ}
    (hN : 1 ≤ N) (hW : 0 ≤ W) (hC : 0 ≤ C)
    (hS : ∀ s ∈ S, |(s : ℝ)| ≤ W) (A : ℤ → ℤ → X →L[ℂ] X)
    (hband : ∀ i j, i - j ∉ S → A i j = 0)
    (hgrowth : ∀ i j : ℤ, (N < |(i : ℝ)| ∨ N < |(j : ℝ)|) →
      ‖A i j‖ ≤ C * (1 + |(i : ℝ)| + |(j : ℝ)|))
    (u : PiLp 2 (fun _ : F => X)) :
    |axialQuadratic (axialLocalizationError N A) u| ≤
      (S.card : ℝ) * (C * (5 + W) * Real.pi ^ 2 * W ^ 2 / (8 * N)) * ‖u‖ ^ 2 := by
  let B := Class56.blockRowOperator (fun i j : F => axialLocalizationError N A i.val j.val)
  change |(⟪u, B u⟫_ℂ).re| ≤ _
  calc
    _ ≤ ‖⟪u, B u⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖u‖ * ‖B u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖B‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg _)
    _ = ‖B‖ * ‖u‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (axialLocalizationError_operator_norm_le F S hN hW hC hS A hband hgrowth) (sq_nonneg _)

end PeriodicAcoustic.Class60
