import PeriodicAcoustic.Class38FiniteBlockInverse

/-! The direct sum of the finite family of physical axial reference
inverses, with norm, adjoint, and individual row identities. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def finiteReferenceGraphSum {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) :
    CellL2 →L[ℂ] formGraph 0 :=
  ∑ r : FiniteReferenceBlock N, (finiteBlockGraph N r).subtypeL.comp (S r)

def finiteReferenceValueSum {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) :
    CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp (finiteReferenceGraphSum S)

theorem finiteReferenceGraphSum_apply {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) (f : CellL2) :
    finiteReferenceGraphSum S f = ∑ r : FiniteReferenceBlock N, (S r f).1 := by
  simp only [finiteReferenceGraphSum,sum_apply,ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]

theorem finiteReferenceValueSum_apply {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) (f : CellL2) :
    finiteReferenceValueSum S f = ∑ r : FiniteReferenceBlock N, finiteBlockValue N r (S r f) := by
  simp only [finiteReferenceValueSum,ContinuousLinearMap.comp_apply,finiteReferenceGraphSum_apply,
    map_sum,finiteBlockValue_apply]

theorem finiteReferenceGraphSum_block {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (r : FiniteReferenceBlock N) (f : CellL2) :
    finiteReferenceGraphProjection N r (finiteReferenceGraphSum S f) = (S r f).1 := by
  classical
  rw [finiteReferenceGraphSum_apply,map_sum,Finset.sum_eq_single r]
  · exact finiteBlockGraph_projection_self N r (S r f)
  · intro m _ hm
    exact finiteBlockGraph_projection_other N (fun h => hm (Subtype.ext h.symm)) (S m f)
  · simp

theorem finiteReferenceGraphSum_noZero {N : ℕ}
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r) (f : CellL2) :
    axialProjection 0 (finiteReferenceGraphSum S f) = 0 := by
  rw [finiteReferenceGraphSum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  rw [← finiteBlockGraph_projection_self N r (S r f),
    finiteReferenceGraphProjection_axialProjection_other N]
  rw [(finiteReferenceLabel_eq_zero_iff N 0).mpr rfl]
  exact Ne.symm (finiteReferenceBlock_ne_zero r)

theorem finiteReferenceGraphSum_weak {N : ℕ} (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : FiniteReferenceBlock N, IsFiniteBlockWeakInverse N r T (S r))
    (f : CellL2) (v : formGraph 0) (hv : axialProjection 0 v = 0) :
    finiteReferenceDiagonalPairing N T v (finiteReferenceGraphSum S f) =
      inner ℂ (formGraphValue 0 v) f := by
  unfold finiteReferenceDiagonalPairing
  simp only [finiteReferenceGraphSum_block]
  have hp (r : FiniteReferenceBlock N) :
      inner ℂ (finiteReferenceGraphProjection N r v) (T (S r f).1) =
        inner ℂ (formGraphValue 0 (finiteReferenceGraphProjection N r v)) f :=
    hS r f ⟨_,(finiteBlockGraph_mem_iff N r _).mpr (finiteReferenceGraphProjection_idempotent N r v)⟩
  simp_rw [hp]
  rw [← sum_inner,← map_sum,sum_finiteReferenceGraphProjection,hv,sub_zero]

theorem finiteReferenceGraphSum_unique {N : ℕ} (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ (r : FiniteReferenceBlock N) f (u : finiteBlockGraph N r),
      (∀ v : finiteBlockGraph N r, inner ℂ v.1 (T u.1) = inner ℂ (finiteBlockValue N r v) f) →
        u = S r f)
    (f : CellL2) (u : formGraph 0) (hu : axialProjection 0 u = 0)
    (hweak : ∀ v : formGraph 0, axialProjection 0 v = 0 →
      finiteReferenceDiagonalPairing N T v u = inner ℂ (formGraphValue 0 v) f) :
    u = finiteReferenceGraphSum S f := by
  classical
  have he (r : FiniteReferenceBlock N) : finiteReferenceGraphProjection N r u = (S r f).1 := by
    let U : finiteBlockGraph N r := ⟨_,(finiteBlockGraph_mem_iff N r _).mpr
      (finiteReferenceGraphProjection_idempotent N r u)⟩
    apply congrArg Subtype.val (hS r f U ?_)
    intro v
    have hv : axialProjection 0 v.1 = 0 := by
      rw [← finiteBlockGraph_projection_self N r v,finiteReferenceGraphProjection_axialProjection_other N]
      rw [(finiteReferenceLabel_eq_zero_iff N 0).mpr rfl]
      exact Ne.symm (finiteReferenceBlock_ne_zero r)
    have h := hweak v.1 hv
    rw [finiteReferenceDiagonalPairing,Finset.sum_eq_single r] at h
    · rw [finiteBlockGraph_projection_self] at h
      exact h
    · intro m _ hm
      rw [finiteBlockGraph_projection_other N (fun hh => hm (Subtype.ext hh)) v,inner_zero_left]
    · simp
  rw [finiteReferenceGraphSum_apply,← show (∑ r : FiniteReferenceBlock N, _) =
      ∑ r : FiniteReferenceBlock N, (S r f).1 from Finset.sum_congr rfl (fun r _ => he r),
    sum_finiteReferenceGraphProjection,hu,sub_zero]

def HasFiniteReferenceRows
    (T : formGraph 0 →L[ℂ] formGraph 0) (R : CellL2 →L[ℂ] CellL2) (ρ : ℝ) : Prop :=
  ∀ (f : CellL2) (m : ℤ), m ≠ 0 →
    ∃ u : formGraph 0, ‖formGraphValue 0 u‖ ≤ ρ*‖f‖ ∧
      axialL2Projection m (formGraphValue 0 u) = axialL2Projection m (R f) ∧
      ∀ v : formGraph 0, axialProjection m v = v →
        inner ℂ v (T u) = inner ℂ (formGraphValue 0 v) f

set_option maxHeartbeats 600000 in
theorem finiteReferenceValueSum_hasRows {N : ℕ} (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : FiniteReferenceBlock N, IsFiniteBlockWeakInverse N r T (S r)) {ρ : ℝ}
    (hNorm : ∀ r : FiniteReferenceBlock N, ‖(finiteBlockValue N r).comp (S r)‖ ≤ ρ) :
    HasFiniteReferenceRows T (finiteReferenceValueSum S) ρ := by
  classical
  intro f m hm
  let r : FiniteReferenceBlock N := ⟨finiteReferenceLabel N m, finiteReferenceLabel_mem hm⟩
  refine ⟨(S r f).1,((finiteBlockValue N r).comp (S r)).le_opNorm f |>.trans
    (mul_le_mul_of_nonneg_right (hNorm r) (norm_nonneg _)),?_,?_⟩
  · have hh : axialProjection m (S r f).1 = axialProjection m (finiteReferenceGraphSum S f) := calc
      _ = axialProjection m (finiteReferenceGraphProjection N r (finiteReferenceGraphSum S f)) :=
        congrArg (axialProjection m) (finiteReferenceGraphSum_block S r f).symm
      _ = finiteReferenceGraphProjection N r (axialProjection m (finiteReferenceGraphSum S f)) :=
        (finiteReferenceGraphProjection_axialProjection_commute N r m _).symm
      _ = _ := finiteReferenceGraphProjection_axialProjection_same N m _
    simpa only [axialProjection_value,finiteReferenceValueSum,ContinuousLinearMap.comp_apply] using
      congrArg (formGraphValue 0) hh
  · intro v hv
    have hr : v ∈ finiteBlockGraph N r :=
      (finiteBlockGraph_mem_iff N r v).mpr (by
        rw [← hv]
        exact finiteReferenceGraphProjection_axialProjection_same N m v)
    exact hS r f ⟨v,hr⟩

theorem finiteReferenceValueSum_adjoint {N : ℕ} (T U : formGraph 0 →L[ℂ] formGraph 0)
    (hAdj : ∀ v u, inner ℂ v (T u) = star (inner ℂ u (U v)))
    (S Q : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : FiniteReferenceBlock N, IsFiniteBlockWeakInverse N r T (S r))
    (hQ : ∀ r : FiniteReferenceBlock N, IsFiniteBlockWeakInverse N r U (Q r)) :
    (finiteReferenceValueSum S).adjoint = finiteReferenceValueSum Q := by
  ext1 g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  have he : inner ℂ g (finiteReferenceValueSum S f) = inner ℂ (finiteReferenceValueSum Q g) f := by
    rw [finiteReferenceValueSum_apply,finiteReferenceValueSum_apply,inner_sum,sum_inner]
    exact Finset.sum_congr rfl fun r _ =>
      finiteBlockWeakInverse_value_adjoint_pairing N r T U hAdj (S r) (Q r) (hS r) (hQ r) g f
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
theorem finiteReferenceValueSum_norm_le {N : ℕ} (T : formGraph 0 →L[ℂ] formGraph 0)
    (S : ∀ r : FiniteReferenceBlock N, CellL2 →L[ℂ] finiteBlockGraph N r)
    (hS : ∀ r : FiniteReferenceBlock N, IsFiniteBlockWeakInverse N r T (S r))
    {γ : ℝ} (hγ : 0 < γ) (s : FiniteReferenceBlock N → ℝ) (hs : ∀ r, |s r| = 1)
    (hIm : ∀ (r : FiniteReferenceBlock N) (u : finiteBlockGraph N r), γ*‖finiteBlockValue N r u‖^2 ≤
      s r*(inner ℂ u.1 (T u.1)).im) :
    ‖finiteReferenceValueSum S‖ ≤ γ⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hγ.le)
  intro f
  let x (r : FiniteReferenceBlock N) := finiteBlockValue N r (S r f)
  let z (r : FiniteReferenceBlock N) := ((s r : ℝ) : ℂ) • x r
  have hsplit : finiteReferenceValueSum S f = ∑ r, x r := finiteReferenceValueSum_apply S f
  have horth (r m : FiniteReferenceBlock N) (hrm : r ≠ m) : inner ℂ (x r) (x m) = 0 := by
    apply inner_eq_zero_of_disjoint_axialSupport _ (finiteBlockValue_support N r (S r f))
      (finiteBlockValue_support N m (S m f))
    exact Set.disjoint_left.mpr fun _ h k => hrm (Subtype.ext (h.symm.trans k))
  have hzorth (r m : FiniteReferenceBlock N) (hrm : r ≠ m) : inner ℂ (z r) (z m) = 0 := by
    dsimp only [z]
    rw [inner_smul_left,inner_smul_right,horth r m hrm,mul_zero,mul_zero]
  have hzx (r : FiniteReferenceBlock N) : ‖z r‖ = ‖x r‖ := by
    dsimp only [z]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hs,one_mul]
  have hsq : ‖finiteReferenceValueSum S f‖^2 = ∑ r, ‖x r‖^2 :=
    hsplit ▸ norm_sum_sq_of_pairwise_orthogonal x horth
  have hzn : ‖∑ r, z r‖ = ‖finiteReferenceValueSum S f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sum_sq_of_pairwise_orthogonal z hzorth,hsq]
    simp only [hzx]
  have hh (r : FiniteReferenceBlock N) :
      γ*‖x r‖^2 ≤ (inner ℂ (z r) f).im := by
    have h := hIm r (S r f)
    rw [hS r f (S r f)] at h
    simpa only [z,inner_smul_left,Complex.conj_ofReal,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,x] using h
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hh r)
  rw [← Finset.mul_sum,← hsq,← Complex.im_sum,← sum_inner] at hsum
  have hb : γ*‖finiteReferenceValueSum S f‖^2 ≤ ‖finiteReferenceValueSum S f‖*‖f‖ := calc
    _ ≤ (inner ℂ (∑ r, z r) f).im := hsum
    _ ≤ |(inner ℂ (∑ r, z r) f).im| := le_abs_self _
    _ ≤ ‖inner ℂ (∑ r, z r) f‖ := Complex.abs_im_le_norm _
    _ ≤ _ := hzn ▸ norm_inner_le_norm (∑ r, z r) f
  rcases eq_or_lt_of_le (norm_nonneg (finiteReferenceValueSum S f)) with h | h
  · rw [← h]
    positivity
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hγ).mpr
    apply le_of_mul_le_mul_right _ h
    nlinarith only [hb]

end PeriodicAcoustic.Class38
