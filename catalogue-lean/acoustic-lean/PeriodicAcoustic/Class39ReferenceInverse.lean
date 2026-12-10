import PeriodicAcoustic.Class39ReferencePartition

/-! A finite family of signed weak inverse blocks gives one physical
reference inverse, at both phases, with exact individual row tests. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

structure IsHalfShiftReferenceInverse (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (Y : CellL2 →L[ℂ] formGraph 0) : Prop where
  weak : ∀ (f : CellL2) (v : formGraph 0),
    inner ℂ v (halfShiftReferencePencil N Tout Tin (Y f)) = inner ℂ (formGraphValue 0 v) f
  unique : ∀ (f : CellL2) (u : formGraph 0),
    (∀ v : formGraph 0, inner ℂ v (halfShiftReferencePencil N Tout Tin u) =
      inner ℂ (formGraphValue 0 v) f) → u = Y f

def HasHalfShiftReferenceRows (N : ℕ) (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (R : CellL2 →L[ℂ] CellL2) (ρ : ℝ) : Prop :=
  ∀ (f : CellL2) (m : ℤ), ∃ u : formGraph 0, ‖formGraphValue 0 u‖ ≤ ρ*‖f‖ ∧
    axialL2Projection m (formGraphValue 0 u) = axialL2Projection m (R f) ∧
    ∀ v : formGraph 0, axialProjection m v = v →
      inner ℂ v (halfShiftReferenceBlockPencil N Tout Tin (finiteReferenceLabel N m) u) =
        inner ℂ (formGraphValue 0 v) f

theorem halfShiftGraphSum_inverse {N : ℕ} (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N Tout Tin r) (S r))
    (hUnique : ∀ (r : HalfShiftReferenceBlock N) f (u : finiteBlockGraph N r),
      (∀ v : finiteBlockGraph N r, inner ℂ v.1 (halfShiftReferenceBlockPencil N Tout Tin r u.1) =
        inner ℂ (finiteBlockValue N r v) f) → u = S r f) :
    IsHalfShiftReferenceInverse N Tout Tin (halfShiftGraphSum S) := by
  constructor
  · intro f v
    rw [halfShiftReferencePencil_inner]
    simp only [halfShiftGraphSum_block]
    have hp (r : HalfShiftReferenceBlock N) :
        inner ℂ (finiteReferenceGraphProjection N r v)
          (halfShiftReferenceBlockPencil N Tout Tin r (S r f).1) =
          inner ℂ (formGraphValue 0 (finiteReferenceGraphProjection N r v)) f :=
      hS r f ⟨_,(finiteBlockGraph_mem_iff N r _).mpr (finiteReferenceGraphProjection_idempotent N r v)⟩
    simp_rw [hp]
    rw [← sum_inner,← map_sum,sum_halfShiftReferenceProjection]
  · intro f u h
    have hp (r : HalfShiftReferenceBlock N) : finiteReferenceGraphProjection N r u = (S r f).1 := by
      let U : finiteBlockGraph N r := ⟨_,(finiteBlockGraph_mem_iff N r _).mpr
        (finiteReferenceGraphProjection_idempotent N r u)⟩
      apply congrArg Subtype.val (hUnique r f U ?_)
      intro v
      simpa only [halfShiftReferencePencil_inner_block_test N Tout Tin r v u,finiteBlockValue_apply] using h v.1
    rw [halfShiftGraphSum_apply,← show (∑ r : HalfShiftReferenceBlock N, _) =
        ∑ r : HalfShiftReferenceBlock N, (S r f).1 from Finset.sum_congr rfl (fun r _ => hp r),
      sum_halfShiftReferenceProjection]

set_option maxHeartbeats 600000 in
theorem halfShiftValueSum_hasRows {N : ℕ} (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N Tout Tin r) (S r))
    {ρ : ℝ} (hNorm : ∀ r : HalfShiftReferenceBlock N, ‖(finiteBlockValue N r).comp (S r)‖ ≤ ρ) :
    HasHalfShiftReferenceRows N Tout Tin (halfShiftValueSum S) ρ := by
  classical
  intro f m
  let r : HalfShiftReferenceBlock N := ⟨finiteReferenceLabel N m,finiteReferenceLabel_mem_all N m⟩
  refine ⟨(S r f).1,((finiteBlockValue N r).comp (S r)).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (hNorm r) (norm_nonneg _)),?_,?_⟩
  · have hh : axialProjection m (S r f).1 = axialProjection m (halfShiftGraphSum S f) := calc
      _ = axialProjection m (finiteReferenceGraphProjection N r (halfShiftGraphSum S f)) :=
        congrArg (axialProjection m) (halfShiftGraphSum_block S r f).symm
      _ = finiteReferenceGraphProjection N r (axialProjection m (halfShiftGraphSum S f)) :=
        (finiteReferenceGraphProjection_axialProjection_commute N r m _).symm
      _ = _ := finiteReferenceGraphProjection_axialProjection_same N m _
    simpa only [axialProjection_value,halfShiftValueSum,ContinuousLinearMap.comp_apply] using
      congrArg (formGraphValue 0) hh
  · intro v hv
    have hr : v ∈ finiteBlockGraph N r := (finiteBlockGraph_mem_iff N r v).mpr (by
      rw [← hv]
      exact finiteReferenceGraphProjection_axialProjection_same N m v)
    exact hS r f ⟨v,hr⟩

theorem halfShiftValueSum_adjoint {N : ℕ} (Tout Tin Uout Uin : formGraph 0 →L[ℂ] formGraph 0)
    (hAdj : ∀ (r : HalfShiftReferenceBlock N) v u,
      inner ℂ v (halfShiftReferenceBlockPencil N Tout Tin r u) =
        star (inner ℂ u (halfShiftReferenceBlockPencil N Uout Uin r v)))
    (S Q : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N Tout Tin r) (S r))
    (hQ : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N Uout Uin r) (Q r)) :
    (halfShiftValueSum S).adjoint = halfShiftValueSum Q := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  have he : inner ℂ g (halfShiftValueSum S f) = inner ℂ (halfShiftValueSum Q g) f := by
    rw [halfShiftValueSum_apply,halfShiftValueSum_apply,inner_sum,sum_inner]
    exact Finset.sum_congr rfl fun r _ =>
      finiteBlockWeakInverse_value_adjoint_pairing N r _ _ (hAdj r) (S r) (Q r) (hS r) (hQ r) g f
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) he

private theorem norm_sum_sq_of_pairwise_orthogonal {ι : Type*} [Fintype ι]
    (v : ι → CellL2) (hv : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i, v i‖^2 = ∑ i, ‖v i‖^2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),sum_inner]
  simp only [inner_sum,RCLike.re_eq_complex_re,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
  · intro j _ hj
    rw [hv i j hj.symm,Complex.zero_re]
  · simp

set_option maxHeartbeats 600000 in
theorem halfShiftValueSum_norm_le {N : ℕ} (Tout Tin : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : HalfShiftReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : HalfShiftReferenceBlock N,
      IsFiniteBlockWeakInverse N r (halfShiftReferenceBlockPencil N Tout Tin r) (S r))
    {γ : ℝ} (hγ : 0 < γ) (s : HalfShiftReferenceBlock N → ℝ) (hs : ∀ r, |s r| = 1)
    (hIm : ∀ (r : HalfShiftReferenceBlock N) (u : finiteBlockGraph N r),
      γ*‖finiteBlockValue N r u‖^2 ≤ s r*(inner ℂ u.1 (halfShiftReferenceBlockPencil N Tout Tin r u.1)).im) :
    ‖halfShiftValueSum S‖ ≤ γ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le)
  intro f
  let x (r : HalfShiftReferenceBlock N) := finiteBlockValue N r (S r f)
  let z (r : HalfShiftReferenceBlock N) := ((s r : ℝ) : ℂ) • x r
  have hsplit : halfShiftValueSum S f = ∑ r, x r := halfShiftValueSum_apply S f
  have horth (r m : HalfShiftReferenceBlock N) (hrm : r ≠ m) : inner ℂ (x r) (x m) = 0 := by
    apply inner_eq_zero_of_disjoint_axialSupport _ (finiteBlockValue_support N r (S r f))
      (finiteBlockValue_support N m (S m f))
    exact Set.disjoint_left.mpr fun _ h k => hrm (Subtype.ext (h.symm.trans k))
  have hzorth (r m : HalfShiftReferenceBlock N) (hrm : r ≠ m) : inner ℂ (z r) (z m) = 0 := by
    dsimp only [z]
    rw [inner_smul_left,inner_smul_right,horth r m hrm,mul_zero,mul_zero]
  have hzx (r : HalfShiftReferenceBlock N) : ‖z r‖ = ‖x r‖ := by
    dsimp only [z]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hs,one_mul]
  have hsq : ‖halfShiftValueSum S f‖^2 = ∑ r, ‖x r‖^2 :=
    hsplit ▸ norm_sum_sq_of_pairwise_orthogonal x horth
  have hzn : ‖∑ r, z r‖ = ‖halfShiftValueSum S f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sum_sq_of_pairwise_orthogonal z hzorth,hsq]
    simp only [hzx]
  have hh (r : HalfShiftReferenceBlock N) : γ*‖x r‖^2 ≤ (inner ℂ (z r) f).im := by
    have h := hIm r (S r f)
    rw [hS r f (S r f)] at h
    simpa only [z,inner_smul_left,Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,x] using h
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hh r)
  rw [← Finset.mul_sum,← hsq,← Complex.im_sum,← sum_inner] at hsum
  have hb : γ*‖halfShiftValueSum S f‖^2 ≤ ‖halfShiftValueSum S f‖*‖f‖ := calc
    _ ≤ (inner ℂ (∑ r, z r) f).im := hsum
    _ ≤ |(inner ℂ (∑ r, z r) f).im| := le_abs_self _
    _ ≤ ‖inner ℂ (∑ r, z r) f‖ := Complex.abs_im_le_norm _
    _ ≤ _ := hzn ▸ norm_inner_le_norm (∑ r, z r) f
  rcases eq_or_lt_of_le (norm_nonneg (halfShiftValueSum S f)) with h | h
  · rw [← h]
    positivity
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hγ).mpr
    apply le_of_mul_le_mul_right _ h
    nlinarith only [hb]

end PeriodicAcoustic.Class39
