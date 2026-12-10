import PeriodicAcoustic.BoundaryBilateralShift
import Mathlib.Logic.Equiv.Nat

/-! Exact finite-rank approximation errors for the square-root bilateral shift. -/

noncomputable section

open Set
open scoped ENNReal InnerProductSpace

namespace PeriodicAcoustic.BoundaryBilateral

open private coordinate_orthonormal reindexIsometry basis from PeriodicAcoustic.BoundaryBilateralShift

private abbrev index := Equiv.intEquivNat

private theorem natAbs_eq_index (n : ℤ) : n.natAbs = (index n + 1) / 2 := by
  cases n with
  | ofNat n =>
    change n = (Equiv.natSumNatEquivNat (.inl n) + 1) / 2
    rw [Equiv.natSumNatEquivNat_apply]
    change n = (2 * n + 1) / 2
    omega
  | negSucc n =>
    change n + 1 = (Equiv.natSumNatEquivNat (.inr n) + 1) / 2
    rw [Equiv.natSumNatEquivNat_apply]
    change n + 1 = (2 * n + 1 + 1) / 2
    omega

def orderedSqrtWeight (j : ℕ) : ℝ := Real.exp (-Real.sqrt (1 + (((j + 1) / 2 : ℕ) : ℝ)))

theorem orderedSqrtWeight_pos (j : ℕ) : 0 < orderedSqrtWeight j := Real.exp_pos _

private theorem orderedSqrtWeight_antitone : Antitone orderedSqrtWeight := by
  intro i j hij
  have h : (1 + (((i + 1) / 2 : ℕ) : ℝ)) ≤ 1 + (((j + 1) / 2 : ℕ) : ℝ) := by
    exact add_le_add_right (by exact_mod_cast (show (i + 1) / 2 ≤ (j + 1) / 2 by omega)) 1
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt h))

theorem sqrtWeight_eq_orderedSqrtWeight (n : ℤ) : sqrtWeight n = orderedSqrtWeight (index n) := by
  have h : (n.natAbs : ℝ) = |(n : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
  simp only [sqrtWeight, orderedSqrtWeight, ← h, natAbs_eq_index n]

private theorem weightedShift_norm_le (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) : ‖weightedShift w M hM hw‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  let D := Class69.hilbertDiagonal basis w M hM hw
  change ‖reindexIsometry (Equiv.subRight (1 : ℤ)) (D x)‖ ≤ M * ‖x‖
  rw [LinearIsometry.norm_map]
  exact (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    (Class69.hilbertDiagonal_opNorm_le basis w M hM hw) (norm_nonneg _))

private theorem evaluation_singletons (N : ℕ) (x : Seq)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun i : Fin (N + 1) => coordinate (index.symm i)))) :
    ∀ n, N < index n → x n = 0 := by
  refine Submodule.span_induction (p := fun x _ => ∀ n, N < index n → x n = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩ n hn
    have hne : n ≠ index.symm i := by
      intro he
      have he' : index n = i := by rw [he, Equiv.apply_symm_apply]
      have := i.isLt
      omega
    simp [coordinate, lp.single_apply, hne]
  · exact fun _ _ => rfl
  · intro x y _ _ hx hy n hn
    change x n + y n = 0
    rw [hx n hn, hy n hn, add_zero]
  · intro c x _ hx n hn
    change c * x n = 0
    rw [hx n hn, mul_zero]

private theorem weightedShift_bound_on_prefix (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hLower : ∀ n, index n ≤ N → δ ≤ |w n|) (x : Seq)
    (hx : x ∈ Submodule.span ℂ (Set.range (fun i : Fin (N + 1) => coordinate (index.symm i)))) :
    δ * ‖x‖ ≤ ‖weightedShift w M hM hw x‖ := by
  let T := weightedShift w M hM hw
  have ht : (∑' n, ‖T x (n + 1)‖ ^ 2) = ∑' n, ‖T x n‖ ^ 2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => ‖T x n‖ ^ 2)
  apply (sq_le_sq₀ (mul_nonneg hδ (norm_nonneg _)) (norm_nonneg _)).mp
  change (δ * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2
  rw [mul_pow, seqNorm x, seqNorm (T x), ← tsum_mul_left, ← ht]
  apply ((seqSummable x).mul_left _).tsum_le_tsum _
    ((seqSummable (T x)).comp_injective (Equiv.addRight (1 : ℤ)).injective)
  intro n
  change δ ^ 2 * ‖x n‖ ^ 2 ≤ ‖T x (n + 1)‖ ^ 2
  rw [show T x (n + 1) = (w n : ℂ) * x n by simp [T, weightedShift_apply], norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow]
  by_cases h : index n ≤ N
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hLower n h) 2) (sq_nonneg _)
  · rw [evaluation_singletons N x hx n (by omega), norm_zero]
    simp

/-- Any rank-at-most-`N` approximation misses a vector in the first `N+1`
input coordinates. -/
theorem weightedShift_finite_rank_error_lower (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hLower : ∀ n, index n ≤ N → δ ≤ |w n|) (A : Seq →L[ℂ] Seq)
    [FiniteDimensional ℂ A.range] (hA : Module.finrank ℂ A.range ≤ N) :
    δ ≤ ‖weightedShift w M hM hw - A‖ := by
  let v (i : Fin (N + 1)) := coordinate (index.symm i)
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let S : W →ₗ[ℂ] Seq := A.toLinearMap.comp W.subtype
  have hv : LinearIndependent ℂ v :=
    coordinate_orthonormal.linearIndependent.comp _ (index.symm.injective.comp Fin.val_injective)
  have hW : Module.finrank ℂ W = N + 1 := by
    simpa only [W, Fintype.card_fin] using finrank_span_eq_card hv
  have hs : Module.finrank ℂ S.range ≤ N :=
    (Submodule.finrank_mono (show S.range ≤ A.range from fun _ ⟨x, h⟩ => ⟨x, h⟩)).trans hA
  have hker : S.ker ≠ ⊥ := by
    intro h
    have hd := S.finrank_range_add_finrank_ker
    rw [h, finrank_bot, add_zero, hW] at hd
    omega
  obtain ⟨x, hx, hx0⟩ := S.ker.ne_bot_iff.mp hker
  have hx' : A x = 0 := hx
  have hnorm : 0 < ‖(x : Seq)‖ := norm_pos_iff.mpr (fun h => hx0 (Subtype.ext h))
  apply le_of_mul_le_mul_right _ hnorm
  refine (weightedShift_bound_on_prefix w M hM hw N hδ hLower x x.property).trans ?_
  simpa only [sub_apply, hx', sub_zero] using (weightedShift w M hM hw - A).le_opNorm (x : Seq)

private theorem mem_span_coordinates (S : Finset ℤ) (x : Seq) (hx : ∀ n ∉ S, x n = 0) :
    x ∈ Submodule.span ℂ (Set.range fun j : S => coordinate j) := by
  classical
  have he : x = ∑ n ∈ S, x n • coordinate n := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, coordinate, lp.single_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hn : n ∈ S
    · simp only [hn, ite_true]
    · simp only [hn, ite_false, hx n hn]
  rw [he]
  exact Submodule.sum_mem _ (fun n hn => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩))

/-- Truncating the first `N` input coordinates leaves a shift bounded by
the largest remaining weight. -/
theorem weightedShift_finite_rank_error_upper (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hUpper : ∀ n, N ≤ index n → |w n| ≤ δ) :
    ∃ A : Seq →L[ℂ] Seq, FiniteDimensional ℂ A.range ∧
      Module.finrank ℂ A.range ≤ N ∧ ‖weightedShift w M hM hw - A‖ ≤ δ := by
  classical
  let T := weightedShift w M hM hw
  let g (n : ℤ) := if index n < N then 0 else w n
  have hg (n : ℤ) : |g n| ≤ δ := by
    by_cases hn : index n < N
    · simpa [g, hn] using hδ
    · simpa [g, hn] using hUpper n (by omega)
  let E := weightedShift g δ hδ hg
  let A := T - E
  let e : ℕ ≃ ℤ := index.symm.trans (Equiv.addRight (1 : ℤ))
  let S := (Finset.range N).map e.toEmbedding
  let v (j : S) := coordinate j
  let W := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hAW : A.range ≤ W := by
    rintro _ ⟨x, rfl⟩
    change A x ∈ Submodule.span ℂ (Set.range v)
    apply mem_span_coordinates S (A x)
    intro n hn
    have hindex : ¬ index (n - 1) < N := by
      intro h
      apply hn
      exact Finset.mem_map.mpr ⟨index (n - 1), Finset.mem_range.mpr h, by
        change index.symm (index (n - 1)) + 1 = n
        rw [Equiv.symm_apply_apply, sub_add_cancel]⟩
    simp [A, T, E, g, hindex, weightedShift_apply]
  refine ⟨A, Submodule.finiteDimensional_of_le hAW, ?_, ?_⟩
  · calc
      Module.finrank ℂ A.range ≤ Module.finrank ℂ W := Submodule.finrank_mono hAW
      _ ≤ Fintype.card S := finrank_range_le_card v
      _ = N := by simp [S]
  · change ‖T - (T - E)‖ ≤ δ
    rw [sub_sub_cancel]
    exact weightedShift_norm_le g δ hδ hg

/-- Best operator-norm approximation by a map of rank at most `N`. -/
def rankApproximationError (T : Seq →L[ℂ] Seq) (N : ℕ) : ℝ :=
  sInf {e | ∃ A : Seq →L[ℂ] Seq, FiniteDimensional ℂ A.range ∧
    Module.finrank ℂ A.range ≤ N ∧ e = ‖T - A‖}

theorem weightedShift_rankApproximationError_bounds (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (N : ℕ) {δL δU : ℝ} (hL : 0 ≤ δL) (hU : 0 ≤ δU)
    (hLower : ∀ n, index n ≤ N → δL ≤ |w n|) (hUpper : ∀ n, N ≤ index n → |w n| ≤ δU) :
    δL ≤ rankApproximationError (weightedShift w M hM hw) N ∧
    rankApproximationError (weightedShift w M hM hw) N ≤ δU := by
  let s := {e | ∃ A : Seq →L[ℂ] Seq, FiniteDimensional ℂ A.range ∧
    Module.finrank ℂ A.range ≤ N ∧ e = ‖weightedShift w M hM hw - A‖}
  change δL ≤ sInf s ∧ sInf s ≤ δU
  obtain ⟨A, hA, hrank, hError⟩ := weightedShift_finite_rank_error_upper w M hM hw N hU hUpper
  have hmem : ‖weightedShift w M hM hw - A‖ ∈ s := ⟨A, hA, hrank, rfl⟩
  constructor
  · apply le_csInf ⟨_, hmem⟩
    rintro _ ⟨B, hDim, hRank, rfl⟩
    exact @weightedShift_finite_rank_error_lower w M hM hw N δL hL hLower B hDim hRank
  · refine le_trans (csInf_le ?_ hmem) hError
    exact ⟨0, by rintro _ ⟨B, _, _, rfl⟩; exact norm_nonneg _⟩

/-- Uniformly bounded positive stretching of the weights preserves the singular scale. -/
theorem sqrtWeight_modified_rankApproximationError (ρ : ℝ) (hρ : 0 < ρ)
    (u : ℤ → ℝ) (L : ℝ) (hu : ∀ n, 1 ≤ u n ∧ u n ≤ L) (T : Seq →L[ℂ] Seq)
    (hT : ∀ x n, T x n = ((u (n - 1) * (sqrtWeight (n - 1) / ρ) : ℝ) : ℂ) * x (n - 1)) (N : ℕ) :
    orderedSqrtWeight N / ρ ≤ rankApproximationError T N ∧
      rankApproximationError T N ≤ L * (orderedSqrtWeight N / ρ) := by
  have hL : 0 ≤ L := zero_le_one.trans ((hu 0).1.trans (hu 0).2)
  let w (n : ℤ) := u n * (sqrtWeight n / ρ)
  let M := L * ρ⁻¹
  have hM : 0 ≤ M := mul_nonneg hL (inv_nonneg.mpr hρ.le)
  have hAbs (n : ℤ) : |w n| = u n * (sqrtWeight n / ρ) :=
    abs_of_nonneg (mul_nonneg (zero_le_one.trans (hu n).1) (div_nonneg (sqrtWeight_pos n).le hρ.le))
  have hw (n : ℤ) : |w n| ≤ M := by
    have hBound : sqrtWeight n ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    rw [hAbs n, show M = L * (1 / ρ) by rw [one_div]]
    exact mul_le_mul (hu n).2 (div_le_div_of_nonneg_right hBound hρ.le)
      (div_nonneg (sqrtWeight_pos n).le hρ.le) hL
  have hEq : T = weightedShift w M hM hw := by
    ext x n
    rw [hT, weightedShift_apply]
  rw [hEq]
  have hδ := (div_pos (orderedSqrtWeight_pos N) hρ).le
  apply weightedShift_rankApproximationError_bounds w M hM hw N hδ (mul_nonneg hL hδ)
  · intro n hn
    rw [hAbs n, sqrtWeight_eq_orderedSqrtWeight]
    exact (div_le_div_of_nonneg_right (orderedSqrtWeight_antitone hn) hρ.le).trans
      (le_mul_of_one_le_left (div_nonneg (orderedSqrtWeight_pos _).le hρ.le) (hu n).1)
  · intro n hn
    rw [hAbs n, sqrtWeight_eq_orderedSqrtWeight]
    exact mul_le_mul (hu n).2 (div_le_div_of_nonneg_right (orderedSqrtWeight_antitone hn) hρ.le)
      (div_nonneg (orderedSqrtWeight_pos _).le hρ.le) hL

/-- The normalized square-root transfer has an exact indexed singular scale. -/
theorem sqrtWeight_rankApproximationError (ρ : ℝ) (hρ : 0 < ρ) (T : Seq →L[ℂ] Seq)
    (hT : ∀ x n, T x n = ((sqrtWeight (n - 1) / ρ : ℝ) : ℂ) * x (n - 1)) (N : ℕ) :
    rankApproximationError T N = orderedSqrtWeight N / ρ := by
  have h := sqrtWeight_modified_rankApproximationError ρ hρ (fun _ => 1) 1 (fun _ => ⟨le_rfl, le_rfl⟩)
    T (fun x n => by simpa only [one_mul] using hT x n) N
  exact le_antisymm (by simpa only [one_mul] using h.2) h.1

theorem orderedSqrtWeight_exp_bounds (N : ℕ) :
    Real.exp (-Real.sqrt (1 + (N : ℝ))) ≤ orderedSqrtWeight N ∧
      orderedSqrtWeight N ≤ Real.exp (-Real.sqrt ((1 + (N : ℝ)) / 2)) := by
  have hu : (((N + 1) / 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (show (N + 1) / 2 ≤ N by omega)
  have hl : ((N + 1 : ℕ) : ℝ) ≤ 2 * (1 + (((N + 1) / 2 : ℕ) : ℝ)) := by
    exact_mod_cast (show (N + 1 : ℕ) ≤ 2 * (1 + (N + 1) / 2) by omega)
  constructor
  · exact Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt (add_le_add_right hu 1)))
  · unfold orderedSqrtWeight
    apply Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt _))
    push_cast at hl
    linarith

end PeriodicAcoustic.BoundaryBilateral
