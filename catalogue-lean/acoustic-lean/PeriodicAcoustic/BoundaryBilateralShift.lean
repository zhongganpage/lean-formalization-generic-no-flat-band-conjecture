import PeriodicAcoustic.Class69CompactHilbertDiagonal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The bilateral weighted shift and its two-sided transfer properties. -/

noncomputable section

open Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic.BoundaryBilateral

abbrev Seq := lp (fun _ : ℤ => ℂ) 2

def mkSeq (f : ℤ → ℂ) (hf : Summable (fun n => ‖f n‖^2)) : Seq :=
  ⟨f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩

@[simp] theorem mkSeq_apply (f : ℤ → ℂ) (hf) (n : ℤ) : mkSeq f hf n = f n := rfl

theorem seqSummable (x : Seq) : Summable (fun n => ‖x n‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.property

theorem seqNorm (x : Seq) : ‖x‖^2 = ∑' n, ‖x n‖^2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

def coordinate (n : ℤ) : Seq := lp.single 2 n 1

private theorem coordinate_orthonormal : Orthonormal ℂ coordinate := by
  constructor
  · intro n
    simp [coordinate, lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞))]
  · intro i j hij
    simp [coordinate, lp.inner_single_left, lp.single_apply, hij]

private theorem coordinate_total : (Submodule.span ℂ (Set.range coordinate))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  apply lp.ext
  funext n
  have hz := (Submodule.mem_orthogonal _ _).mp hx (coordinate n) (Submodule.subset_span ⟨n,rfl⟩)
  simpa [coordinate, lp.inner_single_left] using hz

private def basis : HilbertBasis ℤ ℂ Seq :=
  HilbertBasis.mkOfOrthogonalEqBot coordinate_orthonormal coordinate_total

@[simp] private theorem basis_repr (x : Seq) (n : ℤ) : basis.repr x n = x n := by
  rw [HilbertBasis.repr_apply_apply]
  simp [basis, coordinate, lp.inner_single_left]

private def reindexLinear (e : ℤ ≃ ℤ) : Seq →ₗ[ℂ] Seq where
  toFun x := mkSeq (fun n => x (e n)) ((seqSummable x).comp_injective e.injective)
  map_add' x y := by apply lp.ext; rfl
  map_smul' c x := by apply lp.ext; rfl

private def reindexIsometry (e : ℤ ≃ ℤ) : Seq →ₗᵢ[ℂ] Seq where
  toLinearMap := reindexLinear e
  norm_map' x := by
    have hSq : ‖reindexLinear e x‖^2 = ‖x‖^2 := by
      rw [seqNorm, seqNorm]
      exact e.tsum_eq (fun n => ‖x n‖^2)
    have h : (‖reindexLinear e x‖-‖x‖)*(‖reindexLinear e x‖+‖x‖) = 0 := by
      nlinarith only [hSq]
    rcases mul_eq_zero.mp h with h | h <;> linarith [norm_nonneg (reindexLinear e x), norm_nonneg x]

private def bilateralTranslate : Seq →L[ℂ] Seq :=
  (reindexIsometry (Equiv.subRight (1 : ℤ))).toContinuousLinearMap

private theorem bilateralTranslate_apply (x : Seq) (n : ℤ) :
    bilateralTranslate x n = x (n-1) := rfl

/-- The convention is `K eₙ = wₙ eₙ₊₁`. -/
def weightedShift (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n, |w n| ≤ M) : Seq →L[ℂ] Seq :=
  bilateralTranslate.comp (Class69.hilbertDiagonal basis w M hM hw)

theorem weightedShift_apply (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n, |w n| ≤ M)
    (x : Seq) (n : ℤ) : weightedShift w M hM hw x n = (w (n-1) : ℂ)*x (n-1) := by
  rw [weightedShift, ContinuousLinearMap.comp_apply, bilateralTranslate_apply]
  simpa only [basis_repr] using Class69.hilbertDiagonal_coeff basis w M hM hw x (n-1)

theorem weightedShift_coordinate (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ n, |w n| ≤ M)
    (n : ℤ) : weightedShift w M hM hw (coordinate n) = (w n : ℂ) • coordinate (n+1) := by
  apply lp.ext
  funext j
  rw [weightedShift_apply]
  have hEq : j-1 = n ↔ j = n+1 := by omega
  simp only [coordinate, lp.single_apply, Pi.single_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j-1 = n
  · simp [hEq.mp h]
  · simp [h, mt hEq.mpr h]

theorem weightedShift_adjoint_apply (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (x : Seq) (n : ℤ) :
    (weightedShift w M hM hw).adjoint x n = (w n : ℂ)*x (n+1) := by
  let K := weightedShift w M hM hw
  have hCoord (v : Seq) (j : ℤ) : inner ℂ (coordinate j) v = v j := by
    simp [coordinate, lp.inner_single_left]
  calc
    K.adjoint x n = inner ℂ (coordinate n) (K.adjoint x) := (hCoord _ _).symm
    _ = inner ℂ (K (coordinate n)) x := K.adjoint_inner_right (coordinate n) x
    _ = (w n : ℂ)*x (n+1) := by
      rw [show K (coordinate n) = _ from weightedShift_coordinate w M hM hw n,
        inner_smul_left, Complex.conj_ofReal, hCoord]

theorem weightedShift_isCompactOperator (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (hTail : ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |w n| ≤ ε) :
    IsCompactOperator (weightedShift w M hM hw) :=
  (Class69.hilbertDiagonal_isCompactOperator basis w M hM hw hTail).clm_comp bilateralTranslate

theorem weightedShift_injective (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0) : Function.Injective (weightedShift w M hM hw) := by
  intro x y h
  apply lp.ext
  funext n
  have hn := congrArg (fun v : Seq => v (n+1)) h
  simp only [weightedShift_apply, add_sub_cancel_right] at hn
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (h0 n)) hn

theorem weightedShift_adjoint_injective (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0) :
    Function.Injective (weightedShift w M hM hw).adjoint := by
  intro x y h
  apply lp.ext
  funext n
  have hn := congrArg (fun v : Seq => v (n-1)) h
  simp only [weightedShift_adjoint_apply, sub_add_cancel] at hn
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (h0 (n-1))) hn

private theorem denseRange_of_adjoint_injective (T : Seq →L[ℂ] Seq)
    (hT : Function.Injective T.adjoint) : DenseRange T := by
  have hk : T.adjoint.ker = ⊥ := LinearMap.ker_eq_bot.mpr hT
  have h := T.adjoint.orthogonal_ker
  rw [hk, Submodule.bot_orthogonal_eq_top, ContinuousLinearMap.adjoint_adjoint] at h
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr h.symm

theorem weightedShift_denseRange (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0) : DenseRange (weightedShift w M hM hw) :=
  denseRange_of_adjoint_injective _ (weightedShift_adjoint_injective w M hM hw h0)

theorem weightedShift_adjoint_denseRange (w : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, |w n| ≤ M) (h0 : ∀ n, w n ≠ 0) : DenseRange (weightedShift w M hM hw).adjoint := by
  apply denseRange_of_adjoint_injective
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact weightedShift_injective w M hM hw h0

private theorem finiteTail_natAbs (v : ℕ → ℝ) (hv : Tendsto v atTop (𝓝 0)) :
    ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |v n.natAbs| ≤ ε := by
  intro ε hε
  have hV : Tendsto (fun j => |v j|) atTop (𝓝 0) := by simpa [Real.norm_eq_abs] using hv.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hV.eventually (ge_mem_nhds hε))
  refine ⟨Finset.Icc (-(N : ℤ)) N, ?_⟩
  intro n hn
  apply hN
  by_contra! h
  exact hn (Finset.mem_Icc.mpr (by omega))

def gaussianWeight (n : ℤ) : ℝ := Real.exp (-((n : ℝ)^2+1))

def sqrtWeight (n : ℤ) : ℝ := Real.exp (-Real.sqrt (1+|(n : ℝ)|))

theorem gaussianWeight_pos (n : ℤ) : 0 < gaussianWeight n := Real.exp_pos _

theorem sqrtWeight_pos (n : ℤ) : 0 < sqrtWeight n := Real.exp_pos _

private theorem gaussianWeight_bound (n : ℤ) : |gaussianWeight n| ≤ 1 := by
  rw [abs_of_pos (gaussianWeight_pos n)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (sq_nonneg _) zero_le_one))

private theorem sqrtWeight_bound (n : ℤ) : |sqrtWeight n| ≤ 1 := by
  rw [abs_of_pos (sqrtWeight_pos n)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))

private theorem gaussianWeight_tail :
    ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |gaussianWeight n| ≤ ε := by
  let v (j : ℕ) := Real.exp (-((j : ℝ)^2+1))
  have hNat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPoly : Tendsto (fun j : ℕ => (j : ℝ)^2+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hNat.eventually_ge_atTop b, eventually_ge_atTop (1 : ℕ)] with j hj hj1
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith only [hj, hj', sq_nonneg ((j : ℝ)-1)]
  have hv : Tendsto v atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hPoly)
  have hEq (n : ℤ) : v n.natAbs = gaussianWeight n := by
    have h : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    simp only [v, gaussianWeight, h, sq_abs]
  simpa only [hEq] using finiteTail_natAbs v hv

private theorem sqrtWeight_tail :
    ∀ ε > 0, ∃ S : Finset ℤ, ∀ n ∉ S, |sqrtWeight n| ≤ ε := by
  let v (j : ℕ) := Real.exp (-Real.sqrt (1+(j : ℝ)))
  have hNat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPlus : Tendsto (fun j : ℕ => 1+(j : ℝ)) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_comm] using
      hNat.comp (tendsto_add_atTop_nat 1)
  have hRoot : Tendsto (fun j : ℕ => Real.sqrt (1+(j : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hPlus
  have hv : Tendsto v atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hRoot)
  have hEq (n : ℤ) : v n.natAbs = sqrtWeight n := by
    have h : (n.natAbs : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
    simp only [v, sqrtWeight, h]
  simpa only [hEq] using finiteTail_natAbs v hv

def gaussianShift : Seq →L[ℂ] Seq := weightedShift gaussianWeight 1 zero_le_one gaussianWeight_bound

def sqrtShift : Seq →L[ℂ] Seq := weightedShift sqrtWeight 1 zero_le_one sqrtWeight_bound

theorem gaussianShift_properties : IsCompactOperator gaussianShift ∧
    Function.Injective gaussianShift ∧ Function.Injective gaussianShift.adjoint ∧
    DenseRange gaussianShift ∧ DenseRange gaussianShift.adjoint := by
  exact ⟨weightedShift_isCompactOperator _ _ _ _ gaussianWeight_tail,
    weightedShift_injective _ _ _ _ (fun n => (gaussianWeight_pos n).ne'),
    weightedShift_adjoint_injective _ _ _ _ (fun n => (gaussianWeight_pos n).ne'),
    weightedShift_denseRange _ _ _ _ (fun n => (gaussianWeight_pos n).ne'),
    weightedShift_adjoint_denseRange _ _ _ _ (fun n => (gaussianWeight_pos n).ne')⟩

theorem sqrtShift_properties : IsCompactOperator sqrtShift ∧
    Function.Injective sqrtShift ∧ Function.Injective sqrtShift.adjoint ∧
    DenseRange sqrtShift ∧ DenseRange sqrtShift.adjoint := by
  exact ⟨weightedShift_isCompactOperator _ _ _ _ sqrtWeight_tail,
    weightedShift_injective _ _ _ _ (fun n => (sqrtWeight_pos n).ne'),
    weightedShift_adjoint_injective _ _ _ _ (fun n => (sqrtWeight_pos n).ne'),
    weightedShift_denseRange _ _ _ _ (fun n => (sqrtWeight_pos n).ne'),
    weightedShift_adjoint_denseRange _ _ _ _ (fun n => (sqrtWeight_pos n).ne')⟩


end PeriodicAcoustic.BoundaryBilateral
