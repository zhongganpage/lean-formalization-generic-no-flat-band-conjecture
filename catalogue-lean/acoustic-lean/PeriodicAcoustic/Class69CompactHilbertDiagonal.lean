import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! A real bounded Hilbert-basis diagonal, with exact symbol norm bounds
and compactness from uniform finite truncation. -/

noncomputable section

open Set Filter
open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate

namespace PeriodicAcoustic.Class69

section Diagonal

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev Coefficients (ι : Type*) := lp (fun _ : ι => ℂ) 2

private theorem coeffSummable (f : Coefficients ι) : Summable (fun i => ‖f i‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mp f.property

private theorem coeffNorm (f : Coefficients ι) : ‖f‖^2 = ∑' i, ‖f i‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) f

private def diagonalValue (w : ι → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) (f : Coefficients ι) :
    Coefficients ι :=
  ⟨fun i => (w i:ℂ)*f i,memℓp_gen (by
    have h : Summable (fun i => ‖(w i:ℂ)*f i‖^2) :=
      ((coeffSummable f).mul_left (C^2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun i => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩

private def diagonalLinear (w : ι → ℝ) (C : ℝ) (hw : ∀ i, |w i| ≤ C) :
    Coefficients ι →ₗ[ℂ] Coefficients ι where
  toFun := diagonalValue w C hw
  map_add' f g := by
    apply lp.ext
    funext i
    change (w i:ℂ)*(f i+g i) = (w i:ℂ)*f i+(w i:ℂ)*g i
    ring
  map_smul' c f := by
    apply lp.ext
    funext i
    change (w i:ℂ)*(c*f i) = c*((w i:ℂ)*f i)
    ring

theorem opNorm_le_of_diagonal_coeff (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C)
    (h : ∀ f i, b.repr (T f) i = (w i:ℂ)*b.repr f i) :
    ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [← b.repr.norm_map (T f),← b.repr.norm_map f,mul_pow,coeffNorm,coeffNorm,← tsum_mul_left]
  apply (coeffSummable _).tsum_le_tsum _ ((coeffSummable (b.repr f)).mul_left _)
  intro i
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)

private theorem diagonalValue_norm_le (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, |w i| ≤ C) (f : Coefficients ι) : ‖diagonalValue w C hw f‖ ≤ C*‖f‖ := by
  let v := diagonalValue w C hw f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,coeffNorm,coeffNorm,← tsum_mul_left]
  apply (coeffSummable v).tsum_le_tsum _ ((coeffSummable f).mul_left _)
  intro i
  change ‖(w i:ℂ)*f i‖^2 ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw i) 2) (sq_nonneg _)

def hilbertDiagonal (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) :
    H →L[ℂ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((diagonalLinear w C hw).mkContinuous C (diagonalValue_norm_le w C hC hw)).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem hilbertDiagonal_coeff (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) (f : H) (i : ι) :
    b.repr (hilbertDiagonal b w C hC hw f) i = (w i:ℂ)*b.repr f i := by
  change b.repr (b.repr.symm (diagonalValue w C hw (b.repr f))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem hilbertDiagonal_opNorm_le (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) : ‖hilbertDiagonal b w C hC hw‖ ≤ C :=
  opNorm_le_of_diagonal_coeff b _ w C hC hw (hilbertDiagonal_coeff b w C hC hw)

theorem hilbertDiagonal_isSymmetric (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C) : (hilbertDiagonal b w C hC hw).toLinearMap.IsSymmetric := by
  intro f g
  change inner ℂ (hilbertDiagonal b w C hC hw f) g = inner ℂ f (hilbertDiagonal b w C hC hw g)
  rw [← b.repr.inner_map_map (hilbertDiagonal b w C hC hw f) g,
    ← b.repr.inner_map_map f (hilbertDiagonal b w C hC hw g),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [hilbertDiagonal_coeff,hilbertDiagonal_coeff]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal]
  ring

private theorem isCompactOperator_rankOne (v u : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ v u) := by
  have hh : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  exact (hh.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight v)).comp_clm (innerSL ℂ u)

private def truncatedHilbertDiagonal (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (S : Finset ι) :
    H →L[ℂ] H :=
  ∑ i ∈ S, (w i:ℂ) • InnerProductSpace.rankOne ℂ (b i) (b i)

private theorem truncatedHilbertDiagonal_compact (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (S : Finset ι) :
    IsCompactOperator (truncatedHilbertDiagonal b w S) := by
  classical
  unfold truncatedHilbertDiagonal
  induction S using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H →L[ℂ] H))
  | insert i S hI ih =>
      rw [Finset.sum_insert hI]
      exact ((isCompactOperator_rankOne (b i) (b i)).smul (w i:ℂ)).add ih

private theorem truncatedHilbertDiagonal_coeff (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (S : Finset ι)
    [DecidableEq ι] (f : H) (i : ι) :
    b.repr (truncatedHilbertDiagonal b w S f) i = if i ∈ S then (w i:ℂ)*b.repr f i else 0 := by
  simp only [truncatedHilbertDiagonal,sum_apply,smul_apply,
    InnerProductSpace.rankOne_apply,← b.repr_apply_apply,map_sum,map_smul,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,HilbertBasis.repr_self,lp.single_apply,
    Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]

theorem hilbertDiagonal_isCompactOperator [CompleteSpace H] (b : HilbertBasis ι ℂ H) (w : ι → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i, |w i| ≤ C)
    (hTail : ∀ ε > 0, ∃ S : Finset ι, ∀ i ∉ S, |w i| ≤ ε) :
    IsCompactOperator (hilbertDiagonal b w C hC hw) := by
  classical
  let D := hilbertDiagonal b w C hC hw
  have hx : D ∈ closure {T : H →L[ℂ] H | IsCompactOperator T} := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := hTail (ε/2) (half_pos hε)
    let T := truncatedHilbertDiagonal b w S
    refine ⟨T,truncatedHilbertDiagonal_compact b w S,?_⟩
    let w' (i : ι) := if i ∈ S then 0 else w i
    have h' (i : ι) : |w' i| ≤ ε/2 := by
      by_cases hi : i ∈ S
      · simpa only [w',ite_eq_left hi,abs_zero] using (half_pos hε).le
      · simpa only [w',ite_eq_right hi] using hS i hi
    have hEq (f : H) (i : ι) : b.repr ((D-T) f) i = (w' i:ℂ)*b.repr f i := by
      simp only [D,T,sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,hilbertDiagonal_coeff,
        truncatedHilbertDiagonal_coeff]
      by_cases hi : i ∈ S <;> simp [w',hi]
    rw [dist_eq_norm]
    exact (opNorm_le_of_diagonal_coeff b (D-T) w' (ε/2) (half_pos hε).le h' hEq).trans_lt (half_lt_self hε)
  rwa [isClosed_setOfPred_isCompactOperator.closure_eq] at hx

end Diagonal

end PeriodicAcoustic.Class69

