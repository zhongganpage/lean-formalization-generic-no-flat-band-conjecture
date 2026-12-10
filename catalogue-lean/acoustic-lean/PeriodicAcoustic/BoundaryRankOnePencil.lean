import PeriodicAcoustic.Class69CompactEigenBlocks
import PeriodicAcoustic.Class69CompactHilbertDiagonal
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! A nonnormal rank-one perturbation of positive compact transfer.
The everywhere-singular pencil comes from a codimension-one isometric
embedding followed by the two boundary rows. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace PeriodicAcoustic.BoundaryRankOne

abbrev Seq := lp (fun _ : ℕ => ℂ) 2
abbrev OneMore := WithLp 2 (Seq × ℂ)

theorem seqSummable (x : Seq) : Summable (fun n => ‖x n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp x.property

theorem seqNorm (x : Seq) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

def mkSeq (f : ℕ → ℂ) (hf : Summable fun n => ‖f n‖ ^ 2) : Seq :=
  ⟨f, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf)⟩

@[simp] theorem mkSeq_apply (f : ℕ → ℂ) (hf) (n : ℕ) : mkSeq f hf n = f n := rfl

private theorem scaledSeq_summable (a : ℕ → ℂ) {M : ℝ} (hM : ∀ n, ‖a n‖ ≤ M) (x : Seq) :
    Summable (fun n => ‖a n * x n‖ ^ 2) := by
  apply ((seqSummable x).mul_left (M ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2) (sq_nonneg _)

/-- Coordinate multiplication by a uniformly bounded symbol. -/
def seqMultiplier (a : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) : Seq →L[ℂ] Seq :=
  let L : Seq →ₗ[ℂ] Seq :=
    { toFun := fun x => mkSeq (fun n => a n * x n) (scaledSeq_summable a hM x)
      map_add' := by
        intro x y
        apply lp.ext
        funext n
        exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext n
        change a n * (c * x n) = c * (a n * x n)
        ring }
  L.mkContinuous M (fun x => by
    have hM₀ : 0 ≤ M := (norm_nonneg (a 0)).trans (hM 0)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM₀ (norm_nonneg _))).mp
    rw [mul_pow, seqNorm x, seqNorm (L x), ← tsum_mul_left]
    apply (seqSummable (L x)).tsum_le_tsum _ ((seqSummable x).mul_left _)
    intro n
    change ‖a n * x n‖ ^ 2 ≤ M ^ 2 * ‖x n‖ ^ 2
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM n) 2) (sq_nonneg _))

@[simp] theorem seqMultiplier_apply (a : ℕ → ℂ) (M : ℝ) (hM) (x : Seq) (n : ℕ) :
    seqMultiplier a M hM x n = a n * x n := rfl

def coordinate (n : ℕ) : Seq := lp.single 2 n (1 : ℂ)

theorem coordinate_orthonormal : Orthonormal ℂ coordinate := by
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
  have hz := (Submodule.mem_orthogonal _ _).mp hx (coordinate n) (Submodule.subset_span ⟨n, rfl⟩)
  simpa [coordinate, lp.inner_single_left] using hz

private def seqBasis : HilbertBasis ℕ ℂ Seq :=
  HilbertBasis.mkOfOrthogonalEqBot coordinate_orthonormal coordinate_total

@[simp] private theorem seqBasis_repr (x : Seq) (n : ℕ) : seqBasis.repr x n = x n := by
  rw [HilbertBasis.repr_apply_apply]
  simp [seqBasis, coordinate, lp.inner_single_left]

theorem seqMultiplier_real_isCompactOperator (w : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ n, ‖(w n : ℂ)‖ ≤ M)
    (hTail : ∀ ε > 0, ∃ S : Finset ℕ, ∀ n ∉ S, |w n| ≤ ε) :
    IsCompactOperator (seqMultiplier (fun n => (w n : ℂ)) M hw) := by
  have hw' : ∀ n, |w n| ≤ M := fun n => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hw n
  have hEq : seqMultiplier (fun n => (w n : ℂ)) M hw = Class69.hilbertDiagonal seqBasis w M hM hw' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext n
    have h := Class69.hilbertDiagonal_coeff seqBasis w M hM hw' x n
    simpa only [seqBasis_repr, seqMultiplier_apply] using h.symm
  rw [hEq]
  exact Class69.hilbertDiagonal_isCompactOperator seqBasis w M hM hw' hTail

def fstL : OneMore →L[ℂ] Seq :=
  (ContinuousLinearMap.fst ℂ Seq ℂ).comp (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).toContinuousLinearMap

def sndL : OneMore →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ Seq ℂ).comp (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).toContinuousLinearMap

private def pairL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →L[ℂ] Seq) (R : X →L[ℂ] ℂ) : X →L[ℂ] OneMore :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).symm.toContinuousLinearMap.comp (L.prod R)

@[simp] theorem fstL_apply (x : OneMore) : fstL x = x.fst := rfl
@[simp] theorem sndL_apply (x : OneMore) : sndL x = x.snd := rfl

@[simp] private theorem pairL_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →L[ℂ] Seq) (R : X →L[ℂ] ℂ) (x : X) :
    pairL L R x = WithLp.toLp 2 (L x, R x) := rfl

def injSeq : Seq →L[ℂ] OneMore := pairL (ContinuousLinearMap.id ℂ Seq) 0
def injScalar : ℂ →L[ℂ] OneMore := pairL 0 (ContinuousLinearMap.id ℂ ℂ)

@[simp] theorem injSeq_apply (x : Seq) : injSeq x = WithLp.toLp 2 (x, 0) := rfl
@[simp] theorem injScalar_apply (x : ℂ) : injScalar x = WithLp.toLp 2 (0, x) := rfl

/-- Multiplication on the sequence factor, extended by zero on the added line. -/
def extendedMultiplier (M : Seq →L[ℂ] Seq) : OneMore →L[ℂ] OneMore := injSeq.comp (M.comp fstL)

@[simp] theorem extendedMultiplier_apply (M : Seq →L[ℂ] Seq) (x : OneMore) :
    extendedMultiplier M x = WithLp.toLp 2 (M x.fst, 0) := rfl

theorem extendedMultiplier_norm_le (M : Seq →L[ℂ] Seq) : ‖extendedMultiplier M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [extendedMultiplier_apply, WithLp.norm_toLp_fst]
  exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le Seq x) (norm_nonneg _))

theorem seqMultiplier_norm_le (a : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) :
    ‖seqMultiplier a M hM‖ ≤ M := by
  unfold seqMultiplier
  apply LinearMap.mkContinuous_norm_le
  exact (norm_nonneg (a 0)).trans (hM 0)

/-! The two boundary rows associated with a columnwise real rotation. -/

structure RotationData where
  a : ℕ → ℝ
  b : ℕ → ℝ
  a_pos : ∀ n, 0 < a n
  b_pos : ∀ n, 0 < b n
  rotation : ∀ n, a n ^ 2 + b n ^ 2 = 1
  p : Seq
  p_norm : ‖p‖ = 1

namespace RotationData

variable (P : RotationData)

theorem a_le_one (n : ℕ) : P.a n ≤ 1 := by
  nlinarith only [P.rotation n, sq_nonneg (P.b n), sq_nonneg (P.a n - 1)]

theorem b_le_one (n : ℕ) : P.b n ≤ 1 := by
  nlinarith only [P.rotation n, sq_nonneg (P.a n), sq_nonneg (P.b n - 1)]

def A : Seq →L[ℂ] Seq := seqMultiplier (fun n => (P.a n : ℂ)) 1 (fun n => by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.a_pos n)]
  exact P.a_le_one n)

def B : Seq →L[ℂ] Seq := seqMultiplier (fun n => (P.b n : ℂ)) 1 (fun n => by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (P.b_pos n)]
  exact P.b_le_one n)

@[simp] theorem A_apply (x : Seq) (n : ℕ) : P.A x n = (P.a n : ℂ) * x n := rfl
@[simp] theorem B_apply (x : Seq) (n : ℕ) : P.B x n = (P.b n : ℂ) * x n := rfl

def left : OneMore →L[ℂ] Seq := P.A.comp fstL - sndL.smulRight (P.B P.p)
def right : OneMore →L[ℂ] Seq := P.B.comp fstL + sndL.smulRight (P.A P.p)

@[simp] theorem left_apply (x : OneMore) (n : ℕ) :
    P.left x n = (P.a n : ℂ) * x.fst n - x.snd * ((P.b n : ℂ) * P.p n) := rfl

@[simp] theorem right_apply (x : OneMore) (n : ℕ) :
    P.right x n = (P.b n : ℂ) * x.fst n + x.snd * ((P.a n : ℂ) * P.p n) := rfl

private theorem rotation_norm_sq (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (x y : ℂ) :
    ‖(a : ℂ) * x - (b : ℂ) * y‖ ^ 2 + ‖(b : ℂ) * x + (a : ℂ) * y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (x.re * x.re + x.im * x.im + y.re * y.re + y.im * y.im) * h

theorem row_norm_sq (x : OneMore) : ‖P.left x‖ ^ 2 + ‖P.right x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [seqNorm (P.left x), seqNorm (P.right x), ← (seqSummable _).tsum_add (seqSummable _)]
  have hp : ‖x.snd • P.p‖ ^ 2 = ‖x.snd‖ ^ 2 := by simp [norm_smul, P.p_norm]
  calc
    _ = ∑' n, (‖x.fst n‖ ^ 2 + ‖(x.snd • P.p) n‖ ^ 2) := by
      apply tsum_congr
      intro n
      rw [left_apply, right_apply]
      simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm x.snd] using
        rotation_norm_sq (P.a n) (P.b n) (P.rotation n) (x.fst n) (x.snd * P.p n)
    _ = ‖x.fst‖ ^ 2 + ‖(x.snd • P.p)‖ ^ 2 := by
      rw [(seqSummable _).tsum_add (seqSummable _), ← seqNorm, ← seqNorm]
    _ = _ := by rw [hp, WithLp.prod_norm_sq_eq_of_L2]

private def joined : OneMore →L[ℂ] WithLp 2 (Seq × Seq) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).symm.toContinuousLinearMap.comp (P.left.prod P.right)

private def joinedIsometry : OneMore →ₗᵢ[ℂ] WithLp 2 (Seq × Seq) :=
  { toLinearMap := P.joined.toLinearMap
    norm_map' := fun x => by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact P.row_norm_sq x }

theorem adjoint_row_sum : P.left.adjoint.comp P.left + P.right.adjoint.comp P.right = 1 := by
  ext x
  apply ext_inner_left ℂ
  intro y
  change inner ℂ y (P.left.adjoint (P.left x) + P.right.adjoint (P.right x)) = inner ℂ y x
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  exact P.joinedIsometry.inner_map_map y x

def transfer : OneMore →L[ℂ] OneMore := P.left.adjoint.comp P.right

theorem pencil_factor (z : ℂ) (hz : z ≠ 0) :
    (1 + z • P.transfer + z⁻¹ • P.transfer.adjoint) =
      (P.left.adjoint + z⁻¹ • P.right.adjoint).comp (P.left + z • P.right) := by
  rw [← P.adjoint_row_sum, transfer, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_add, smul_smul,
    mul_inv_cancel₀ hz, one_smul]
  abel

theorem pencil_has_kernel_of_row_has_kernel (z : ℂ) (hz : z ≠ 0) (x : OneMore)
    (hx : (P.left + z • P.right) x = 0) :
    (1 + z • P.transfer + z⁻¹ • P.transfer.adjoint) x = 0 := by
  rw [P.pencil_factor z hz]
  change (P.left.adjoint + z⁻¹ • P.right.adjoint) ((P.left + z • P.right) x) = 0
  rw [hx, map_zero]

private theorem left_add_smul_right_apply (z : ℂ) (x : OneMore) (n : ℕ) :
    (P.left + z • P.right) x n =
      ((P.a n : ℂ) + z * (P.b n : ℂ)) * x.fst n +
        (z * (P.a n : ℂ) - (P.b n : ℂ)) * (x.snd * P.p n) := by
  change P.left x n + z * P.right x n = _
  rw [left_apply, right_apply]
  ring

private theorem finite_positive_lower (f : ℕ → ℝ) (hf : ∀ n, 0 < f n) (N : ℕ) :
    ∃ l : ℝ, 0 < l ∧ ∀ n < N, l ≤ f n := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨l, hl, hsmall⟩ := ih
    refine ⟨min l (f N), lt_min hl (hf N), fun n hn => ?_⟩
    by_cases he : n = N
    · subst n
      exact min_le_right _ _
    · exact (min_le_left _ _).trans (hsmall n (by omega))

/-- The rows lose one dimension at every nonzero multiplier whenever
the diagonal entries stay uniformly away from zero on sufficiently far tails. -/
theorem pencil_has_nonzero_kernel (z : ℂ) (hz : z ≠ 0)
    (hTail : ∃ l : ℝ, 0 < l ∧ ∃ N : ℕ, ∀ n ≥ N, l ≤ ‖(P.a n : ℂ) + z * (P.b n : ℂ)‖) :
    ∃ x : OneMore, x ≠ 0 ∧ (1 + z • P.transfer + z⁻¹ • P.transfer.adjoint) x = 0 := by
  let den (n : ℕ) : ℂ := (P.a n : ℂ) + z * (P.b n : ℂ)
  by_cases hzDen : ∃ n, den n = 0
  · obtain ⟨n, hn⟩ := hzDen
    let x := injSeq (lp.single 2 n (1 : ℂ))
    refine ⟨x, ?_, P.pencil_has_kernel_of_row_has_kernel z hz x ?_⟩
    · intro h
      have hval := congrArg (fun x : OneMore => x.fst n) h
      simp [x, lp.single_apply] at hval
    · apply lp.ext
      funext j
      rw [P.left_add_smul_right_apply]
      change den j * _ + _ * (_ * _) = _
      by_cases hj : j = n
      · subst j
        simp [x, hn, lp.single_apply]
      · simp [x, hj, lp.single_apply]
  · have hden : ∀ n, den n ≠ 0 := fun n hz => hzDen ⟨n, hz⟩
    obtain ⟨l, hl, N, hN⟩ := hTail
    obtain ⟨m, hm, hsmall⟩ := finite_positive_lower (fun n => ‖den n‖)
      (fun n => norm_pos_iff.mpr (hden n)) N
    have hmin : 0 < min l m := lt_min hl hm
    have hbound (n : ℕ) : min l m ≤ ‖den n‖ := by
      by_cases hn : n < N
      · exact (min_le_right _ _).trans (hsmall n hn)
      · exact (min_le_left _ _).trans (hN n (by omega))
    let q (n : ℕ) : ℂ := ((P.b n : ℂ) - z * (P.a n : ℂ)) / den n
    have hq (n : ℕ) : ‖q n‖ ≤ (1 + ‖z‖) / min l m := by
      dsimp [q]
      rw [norm_div]
      have hn : ‖(P.b n : ℂ) - z * (P.a n : ℂ)‖ ≤ 1 + ‖z‖ := calc
        _ ≤ ‖(P.b n : ℂ)‖ + ‖z * (P.a n : ℂ)‖ := norm_sub_le _ _
        _ = P.b n + ‖z‖ * P.a n := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (P.a_pos n), abs_of_pos (P.b_pos n)]
        _ ≤ _ := by
          apply add_le_add (P.b_le_one n)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (P.a_le_one n) (norm_nonneg z)
      exact (div_le_div_of_nonneg_right hn (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hmin (hbound n))
    let x : OneMore := WithLp.toLp 2 (seqMultiplier q _ hq P.p, 1)
    refine ⟨x, ?_, P.pencil_has_kernel_of_row_has_kernel z hz x ?_⟩
    · intro h
      have hval := congrArg (fun x : OneMore => x.snd) h
      simp [x] at hval
    · apply lp.ext
      funext n
      rw [P.left_add_smul_right_apply]
      change den n * (q n * P.p n) + (z * (P.a n : ℂ) - (P.b n : ℂ)) * (1 * P.p n) = 0
      rw [one_mul, ← mul_assoc, show den n * q n = (P.b n : ℂ) - z * (P.a n : ℂ) by
        change den n * (((P.b n : ℂ) - z * (P.a n : ℂ)) / den n) = _
        rw [mul_comm, div_mul_cancel₀ _ (hden n)]]
      ring

private theorem realMultiplier_symmetric (a : ℕ → ℝ) (M : ℝ)
    (hM : ∀ n, ‖(a n : ℂ)‖ ≤ M) :
    (seqMultiplier (fun n => (a n : ℂ)) M hM).toLinearMap.IsSymmetric := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [ContinuousLinearMap.coe_coe, seqMultiplier_apply, RCLike.inner_apply',
    map_mul, Complex.conj_ofReal]
  ring

theorem left_adjoint_apply (y : Seq) :
    P.left.adjoint y = WithLp.toLp 2 (P.A y, -inner ℂ (P.B P.p) y) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (P.A x.fst - x.snd • P.B P.p) y =
    inner ℂ x (WithLp.toLp 2 (P.A y, -inner ℂ (P.B P.p) y))
  rw [inner_sub_left, inner_smul_left, WithLp.prod_inner_apply]
  have h : P.A.toLinearMap.IsSymmetric := realMultiplier_symmetric _ _ _
  have hxy : inner ℂ (P.A x.fst) y = inner ℂ x.fst (P.A y) := h x.fst y
  rw [hxy]
  simp [RCLike.inner_apply, sub_eq_add_neg, mul_comm]

theorem right_adjoint_apply (y : Seq) :
    P.right.adjoint y = WithLp.toLp 2 (P.B y, inner ℂ (P.A P.p) y) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (P.B x.fst + x.snd • P.A P.p) y =
    inner ℂ x (WithLp.toLp 2 (P.B y, inner ℂ (P.A P.p) y))
  rw [inner_add_left, inner_smul_left, WithLp.prod_inner_apply]
  have h : P.B.toLinearMap.IsSymmetric := realMultiplier_symmetric _ _ _
  have hxy : inner ℂ (P.B x.fst) y = inner ℂ x.fst (P.B y) := h x.fst y
  rw [hxy]
  simp [RCLike.inner_apply, mul_comm]

private theorem positiveMultiplier_injective (a : ℕ → ℝ) (M : ℝ)
    (hM : ∀ n, ‖(a n : ℂ)‖ ≤ M) (ha : ∀ n, 0 < a n) :
    Function.Injective (seqMultiplier (fun n => (a n : ℂ)) M hM) := by
  intro x y hxy
  apply lp.ext
  funext n
  have h := congrArg (fun v : Seq => v n) hxy
  simp only [seqMultiplier_apply] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ha n).ne') h

private theorem left_adjoint_injective : Function.Injective P.left.adjoint := by
  intro x y h
  rw [P.left_adjoint_apply, P.left_adjoint_apply] at h
  have hxy : P.A x = P.A y := congrArg (fun v : OneMore => v.fst) h
  exact positiveMultiplier_injective _ _ _ P.a_pos hxy

private theorem right_adjoint_injective : Function.Injective P.right.adjoint := by
  intro x y h
  rw [P.right_adjoint_apply, P.right_adjoint_apply] at h
  have hxy : P.B x = P.B y := congrArg (fun v : OneMore => v.fst) h
  exact positiveMultiplier_injective _ _ _ P.b_pos hxy

private theorem eq_zero_of_diag_row_eq_zero (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (q : ℕ → ℂ) (hq : ¬ Memℓp (fun n => q n / (a n : ℂ)) 2) (x : OneMore)
    (hx : ∀ n, (a n : ℂ) * x.fst n + x.snd * q n = 0) : x = 0 := by
  have ht : x.snd = 0 := by
    by_contra hne
    let f : Seq := -x.snd⁻¹ • x.fst
    have hEq : (fun n => q n / (a n : ℂ)) = ⇑f := by
      funext n
      change q n / (a n : ℂ) = -x.snd⁻¹ * x.fst n
      have hd : x.snd ≠ 0 := hne
      have hw : (a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha n).ne'
      field_simp
      linear_combination hx n
    exact hq (hEq.symm ▸ f.property)
  have hx0 : x.fst = 0 := by
    apply lp.ext
    funext n
    have he := hx n
    rw [ht, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (ha n).ne')
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).injective
  exact Prod.ext hx0 ht

theorem transfer_injective
    (hR : ¬ Memℓp (fun n => ((P.a n : ℂ) * P.p n) / (P.b n : ℂ)) 2) :
    Function.Injective P.transfer := by
  have hInject : Function.Injective P.right :=
    (injective_iff_map_eq_zero P.right).mpr (fun x hx =>
      eq_zero_of_diag_row_eq_zero P.b P.b_pos _ hR x (fun n => by
        have h := congrArg (fun y : Seq => y n) hx
        simpa only [right_apply, lp.coeFn_zero, Pi.zero_apply] using h))
  exact P.left_adjoint_injective.comp hInject

theorem transfer_adjoint_injective
    (hL : ¬ Memℓp (fun n => ((P.b n : ℂ) * P.p n) / (P.a n : ℂ)) 2) :
    Function.Injective P.transfer.adjoint := by
  have hneg : ¬ Memℓp (fun n => (-((P.b n : ℂ) * P.p n)) / (P.a n : ℂ)) 2 := by
    intro hn
    apply hL
    have hEq : (-(fun n => (-((P.b n : ℂ) * P.p n)) / (P.a n : ℂ))) =
        fun n => ((P.b n : ℂ) * P.p n) / (P.a n : ℂ) := by
      funext n
      change -(-((P.b n : ℂ) * P.p n) / (P.a n : ℂ)) = _
      rw [neg_div, neg_neg]
    exact hEq ▸ hn.neg
  have hInject : Function.Injective P.left :=
    (injective_iff_map_eq_zero P.left).mpr (fun x hx =>
      eq_zero_of_diag_row_eq_zero P.a P.a_pos _ hneg x (fun n => by
        have h := congrArg (fun y : Seq => y n) hx
        simpa only [left_apply, lp.coeFn_zero, Pi.zero_apply, sub_eq_add_neg, mul_neg] using h))
  rw [transfer, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  exact P.right_adjoint_injective.comp hInject

/-- The positive diagonal of the two boundary rows away from the added coordinate. -/
def tailWeight (n : ℕ) : ℝ := P.a n * P.b n

theorem tailWeight_pos (n : ℕ) : 0 < P.tailWeight n := mul_pos (P.a_pos n) (P.b_pos n)

theorem tailWeight_le_one (n : ℕ) : P.tailWeight n ≤ 1 := by
  simpa [tailWeight] using mul_le_mul (P.a_le_one n) (P.b_le_one n) (P.b_pos n).le zero_le_one

def sqrtTail : Seq →L[ℂ] Seq :=
  seqMultiplier (fun n => (Real.sqrt (P.tailWeight n) : ℂ)) 1 (fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (P.tailWeight_le_one n))

@[simp] theorem sqrtTail_apply (x : Seq) (n : ℕ) :
    P.sqrtTail x n = (Real.sqrt (P.tailWeight n) : ℂ) * x n := rfl

def referenceFactor (q : Seq) : OneMore →L[ℂ] Seq := P.sqrtTail.comp fstL + sndL.smulRight q

@[simp] theorem referenceFactor_apply (q : Seq) (x : OneMore) (n : ℕ) :
    P.referenceFactor q x n = (Real.sqrt (P.tailWeight n) : ℂ) * x.fst n + x.snd * q n := rfl

theorem referenceFactor_adjoint_apply (q y : Seq) :
    (P.referenceFactor q).adjoint y = WithLp.toLp 2 (P.sqrtTail y, inner ℂ q y) := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (P.sqrtTail x.fst + x.snd • q) y =
    inner ℂ x (WithLp.toLp 2 (P.sqrtTail y, inner ℂ q y))
  rw [inner_add_left, inner_smul_left, WithLp.prod_inner_apply]
  have h : P.sqrtTail.toLinearMap.IsSymmetric := realMultiplier_symmetric _ _ _
  have hxy : inner ℂ (P.sqrtTail x.fst) y = inner ℂ x.fst (P.sqrtTail y) := h x.fst y
  rw [hxy]
  simp [RCLike.inner_apply, mul_comm]

/-- The positive reference is a squared compact row plus projection onto
the added coordinate. Its off-diagonal column is `a² p` when `q` is chosen below. -/
def positiveReference (q : Seq) : OneMore →L[ℂ] OneMore :=
  (P.referenceFactor q).adjoint.comp (P.referenceFactor q) + injScalar.comp sndL

theorem positiveReference_fst (q : Seq) (x : OneMore) (n : ℕ) :
    (P.positiveReference q x).fst n = (P.tailWeight n : ℂ) * x.fst n + x.snd * P.sqrtTail q n := by
  change ((P.referenceFactor q).adjoint (P.referenceFactor q x) + injScalar x.snd).fst n = _
  rw [P.referenceFactor_adjoint_apply, injScalar_apply]
  change P.sqrtTail (P.referenceFactor q x) n + 0 = _
  rw [add_zero, sqrtTail_apply, referenceFactor_apply, sqrtTail_apply]
  have hs : (Real.sqrt (P.tailWeight n) : ℂ) ^ 2 = (P.tailWeight n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (P.tailWeight_pos n).le]
  linear_combination x.fst n * hs

theorem positiveReference_snd (q : Seq) (x : OneMore) :
    (P.positiveReference q x).snd = inner ℂ q (P.referenceFactor q x) + x.snd := by
  change ((P.referenceFactor q).adjoint (P.referenceFactor q x) + injScalar x.snd).snd = _
  rw [P.referenceFactor_adjoint_apply, injScalar_apply]
  rfl

theorem transfer_snd (x : OneMore) :
    (P.transfer x).snd = -inner ℂ (P.B P.p) (P.right x) := by
  change (P.left.adjoint (P.right x)).snd = _
  rw [P.left_adjoint_apply]
  rfl

theorem positiveReference_inner (q : Seq) (x : OneMore) :
    inner ℂ x (P.positiveReference q x) = (‖P.referenceFactor q x‖ : ℂ) ^ 2 + (‖x.snd‖ : ℂ) ^ 2 := by
  change inner ℂ x ((P.referenceFactor q).adjoint (P.referenceFactor q x) + injScalar x.snd) = _
  rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, injScalar_apply, WithLp.prod_inner_apply]
  simp [inner_self_eq_norm_sq_to_K]

theorem positiveReference_symmetric (q : Seq) : (P.positiveReference q).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℂ ((P.referenceFactor q).adjoint (P.referenceFactor q x) + injScalar x.snd) y =
    inner ℂ x ((P.referenceFactor q).adjoint (P.referenceFactor q y) + injScalar y.snd)
  rw [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right, injScalar_apply, injScalar_apply,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp

theorem positiveReference_injective (q : Seq) : Function.Injective (P.positiveReference q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hn := congrArg Complex.re (P.positiveReference_inner q x)
  rw [hx, inner_zero_right] at hn
  rw [Complex.add_re] at hn
  rw [Complex.zero_re, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_re] at hn
  have hs : x.snd = 0 := by
    apply norm_eq_zero.mp
    nlinarith only [hn, sq_nonneg ‖P.referenceFactor q x‖, sq_nonneg ‖x.snd‖, norm_nonneg x.snd]
  have hf : P.referenceFactor q x = 0 := by
    apply norm_eq_zero.mp
    rw [hs, norm_zero] at hn
    nlinarith only [hn, sq_nonneg ‖P.referenceFactor q x‖, norm_nonneg (P.referenceFactor q x)]
  have hx0 : x.fst = 0 := by
    apply lp.ext
    funext n
    have he := congrArg (fun y : Seq => y n) hf
    simp only [referenceFactor_apply, hs, zero_mul, add_zero, lp.coeFn_zero, Pi.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (P.tailWeight_pos n)).ne')
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).injective
  exact Prod.ext hx0 hs

theorem positiveReference_isCompactOperator (q : Seq)
    (hTail : ∀ ε > 0, ∃ S : Finset ℕ, ∀ n ∉ S, Real.sqrt (P.tailWeight n) ≤ ε) :
    IsCompactOperator (P.positiveReference q) := by
  have hD : IsCompactOperator P.sqrtTail :=
    seqMultiplier_real_isCompactOperator _ _ zero_le_one _ (fun ε hε => by
      obtain ⟨S,hS⟩ := hTail ε hε
      exact ⟨S,fun n hn => by simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using hS n hn⟩)
  have hI := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  have hQ : IsCompactOperator (sndL.smulRight q) := by
    convert (hI.clm_comp ((ContinuousLinearMap.id ℂ ℂ).smulRight q)).comp_clm sndL using 1 <;> rfl
  have hF : IsCompactOperator (P.referenceFactor q) := (hD.comp_clm fstL).add hQ
  have hProj : IsCompactOperator (injScalar.comp sndL) := by
    convert (hI.clm_comp injScalar).comp_clm sndL using 1 <;> rfl
  exact (hF.clm_comp (P.referenceFactor q).adjoint).add hProj

/-- The transfer and positive reference have the same large row. Their
difference is exactly a rank-one change supported in the added row. -/
theorem transfer_rankOne_perturbation (q : Seq)
    (hq : ∀ n, (Real.sqrt (P.tailWeight n) : ℂ) * q n = (P.a n : ℂ) ^ 2 * P.p n) :
    ∃ v : OneMore, P.transfer = P.positiveReference q + InnerProductSpace.rankOne ℂ (injScalar 1) v := by
  let R : OneMore →L[ℂ] ℂ := sndL.comp (P.transfer - P.positiveReference q)
  refine ⟨R.adjoint 1, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hTail (n : ℕ) : (P.transfer x).fst n = (P.positiveReference q x).fst n := by
    change (P.left.adjoint (P.right x)).fst n =
      ((P.referenceFactor q).adjoint (P.referenceFactor q x) + injScalar x.snd).fst n
    rw [P.left_adjoint_apply, P.referenceFactor_adjoint_apply]
    change (P.A (P.right x)) n = (P.sqrtTail (P.referenceFactor q x)) n + 0
    rw [add_zero, A_apply, right_apply, sqrtTail_apply, referenceFactor_apply]
    have hs : (Real.sqrt (P.tailWeight n) : ℂ) ^ 2 = (P.a n : ℂ) * (P.b n : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (P.tailWeight_pos n).le, tailWeight, Complex.ofReal_mul]
    linear_combination -(x.fst n) * hs - x.snd * hq n
  have hR : inner ℂ (R.adjoint 1) x = R x := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [RCLike.inner_apply]
  rw [add_apply, InnerProductSpace.rankOne_apply, hR]
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ Seq ℂ).injective
  refine Prod.ext ?_ ?_
  · change (P.transfer x).fst = (P.positiveReference q x).fst + R x • 0
    rw [smul_zero, add_zero]
    exact lp.ext (funext hTail)
  · change (P.transfer x).snd = (P.positiveReference q x).snd + R x * 1
    change (P.transfer x).snd = (P.positiveReference q x).snd +
      ((P.transfer x).snd - (P.positiveReference q x).snd) * 1
    ring

end RotationData

end PeriodicAcoustic.BoundaryRankOne
