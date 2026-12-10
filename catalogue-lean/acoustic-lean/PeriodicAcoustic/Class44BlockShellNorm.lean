import PeriodicAcoustic.Class38LayeredPhysicalBridgeNorm
import PeriodicAcoustic.Class44RankWeightedShell

/-! The physical norm bound from the squared channel block bounds. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38

/-- A finite collection of first transverse channels recovers the physical
value when every other channel vanishes. -/
theorem firstChannel_sum_eq_of_supported (I : Finset ℤ) (u : CellL2)
    (hu : ∀ m ∉ I, firstChannelL2Projection m u = 0) :
    (∑ m ∈ I, firstChannelL2Projection m u) = u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [mFourierBasis_repr, mFourierBasis_repr, ← coefficientCLM_apply, map_sum]
  simp only [coefficientCLM_apply, firstChannelL2Projection_coeff]
  rw [Finset.sum_eq_single (n 1)]
  · simp
  · intro m _ h
    exact ite_eq_right (Ne.symm h)
  · intro hn
    have h := firstChannelL2Projection_coeff (n 1) u n
    rw [hu _ hn, ← coefficientCLM_apply, map_zero, ite_eq_left rfl] at h
    simpa using h.symm

private theorem firstChannel_sum_norm_sq_eq_of_supported (I : Finset ℤ) (u : CellL2)
    (hu : ∀ m ∉ I, firstChannelL2Projection m u = 0) :
    (∑ m ∈ I, ‖firstChannelL2Projection m u‖^2) = ‖u‖^2 := by
  rw [← (firstChannelL2Projection_norm_hasSum u).tsum_eq,
    tsum_eq_sum (s := I) (fun m hm => by rw [hu m hm, norm_zero, zero_pow (by decide)])]

/-- The sum of squares of the individual channel bounds controls the full
pairing. Both channels retain their full last-coordinate subspace. -/
theorem firstChannel_pairing_le_frobenius_of_supported (I J : Finset ℤ)
    (M : CellL2 →L[ℂ] CellL2) (C : ℤ → ℤ → ℝ) (u v : CellL2)
    (hu : ∀ m ∉ J, firstChannelL2Projection m u = 0)
    (hv : ∀ n ∉ I, firstChannelL2Projection n v = 0)
    (hpair : ∀ n ∈ I, ∀ m ∈ J,
      ‖inner ℂ (firstChannelL2Projection n v) (M (firstChannelL2Projection m u))‖ ≤
        C n m * (‖firstChannelL2Projection n v‖ * ‖firstChannelL2Projection m u‖)) :
    ‖inner ℂ v (M u)‖ ≤ Real.sqrt (∑ n ∈ I, ∑ m ∈ J, (C n m)^2) * (‖v‖ * ‖u‖) := by
  classical
  let W (r : ℤ × ℤ) := C r.1 r.2
  let V (r : ℤ × ℤ) := ‖firstChannelL2Projection r.1 v‖ * ‖firstChannelL2Projection r.2 u‖
  have hE : (∑ r ∈ I ×ˢ J, (V r)^2) = (‖v‖ * ‖u‖)^2 := by
    rw [Finset.sum_product, mul_pow]
    simp only [V, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [firstChannel_sum_norm_sq_eq_of_supported I v hv,
      firstChannel_sum_norm_sq_eq_of_supported J u hu]
  have h0 := firstChannel_sum_eq_of_supported I v hv
  have h1 := firstChannel_sum_eq_of_supported J u hu
  calc
    _ = ‖∑ n ∈ I, ∑ m ∈ J,
        inner ℂ (firstChannelL2Projection n v) (M (firstChannelL2Projection m u))‖ := by
      conv_lhs => rw [← h0, ← h1, map_sum, sum_inner]
      simp only [inner_sum]
    _ ≤ ∑ n ∈ I, ∑ m ∈ J, C n m *
        (‖firstChannelL2Projection n v‖ * ‖firstChannelL2Projection m u‖) := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum (fun n hn => (norm_sum_le _ _).trans
        (Finset.sum_le_sum (hpair n hn)))
    _ = ∑ r ∈ I ×ˢ J, W r * V r := (Finset.sum_product I J (fun r => W r * V r)).symm
    _ ≤ Real.sqrt (∑ r ∈ I ×ˢ J, (W r)^2) *
        Real.sqrt (∑ r ∈ I ×ˢ J, (V r)^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [hE, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Finset.sum_product]

/-- Each channel block's Hilbert–Schmidt norm is a valid coefficient in the
full squared-sum bound. -/
theorem shellPairing_le_sqrt_hilbertSchmidtSq
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : Submodule ℂ E) (T : Submodule ℂ F) [FiniteDimensional ℂ S]
    [S.HasOrthogonalProjection] [T.HasOrthogonalProjection] (M : E →L[ℂ] F)
    (u : E) (v : F) (hu : u ∈ S) (hv : v ∈ T) :
    ‖inner ℂ v (M u)‖ ≤ Real.sqrt (shellHilbertSchmidtSq S T M) * (‖v‖ * ‖u‖) := by
  let Q := T.starProjection.comp (M.comp S.starProjection)
  have hQ := shellCompression_norm_sq_le_hilbertSchmidtSq S T M
  have hHS : 0 ≤ shellHilbertSchmidtSq S T M := (sq_nonneg _).trans hQ
  have hle : ‖Q‖ ≤ Real.sqrt (shellHilbertSchmidtSq S T M) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt hHS]
  have hp : inner ℂ v (Q u) = inner ℂ v (M u) := by
    simp only [Q, ContinuousLinearMap.comp_apply, S.starProjection_eq_self_iff.mpr hu]
    rw [← T.inner_starProjection_left_eq_right, T.starProjection_eq_self_iff.mpr hv]
  rw [← hp]
  calc
    _ ≤ ‖v‖ * ‖Q u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (Real.sqrt (shellHilbertSchmidtSq S T M) * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((Q.le_opNorm u).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- Physical shell compression is bounded by the square sum of the
Hilbert–Schmidt norms of its channel blocks. -/
theorem shellCompression_le_channelHilbertSchmidtSum
    (S T : Submodule ℂ CellL2) [S.HasOrthogonalProjection] [T.HasOrthogonalProjection]
    (I J : Finset ℤ) (S₁ T₁ : ℤ → Submodule ℂ CellL2)
    [∀ m, FiniteDimensional ℂ (S₁ m)] [∀ m, (S₁ m).HasOrthogonalProjection]
    [∀ n, (T₁ n).HasOrthogonalProjection] (M : CellL2 →L[ℂ] CellL2)
    (hS : ∀ m u, firstChannelL2Projection m (S.starProjection u) ∈ S₁ m)
    (hT : ∀ n v, firstChannelL2Projection n (T.starProjection v) ∈ T₁ n)
    (hSout : ∀ m ∉ J, ∀ u, firstChannelL2Projection m (S.starProjection u) = 0)
    (hTout : ∀ n ∉ I, ∀ v, firstChannelL2Projection n (T.starProjection v) = 0) :
    ‖T.starProjection.comp (M.comp S.starProjection)‖ ≤
      Real.sqrt (∑ n ∈ I, ∑ m ∈ J, shellHilbertSchmidtSq (S₁ m) (T₁ n) M) := by
  let C (n m : ℤ) := Real.sqrt (shellHilbertSchmidtSq (S₁ m) (T₁ n) M)
  let R := Real.sqrt (∑ n ∈ I, ∑ m ∈ J, shellHilbertSchmidtSq (S₁ m) (T₁ n) M)
  have hHS (n m : ℤ) : 0 ≤ shellHilbertSchmidtSq (S₁ m) (T₁ n) M :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hC (n m : ℤ) : (C n m)^2 = shellHilbertSchmidtSq (S₁ m) (T₁ n) M :=
    Real.sq_sqrt (hHS n m)
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (Real.sqrt_nonneg _)
  intro u v hu hv
  change (inner ℂ (T.starProjection (M (S.starProjection u))) v).re ≤ R
  rw [T.inner_starProjection_left_eq_right, ← RCLike.re_eq_complex_re,
    inner_re_symm, RCLike.re_eq_complex_re]
  refine (Complex.re_le_norm _).trans ?_
  have h := firstChannel_pairing_le_frobenius_of_supported I J M C
    (S.starProjection u) (T.starProjection v)
    (fun m hm => hSout m hm u) (fun n hn => hTout n hn v)
    (fun n _ m _ => shellPairing_le_sqrt_hilbertSchmidtSq (S₁ m) (T₁ n) M _ _
      (hS m u) (hT n v))
  simp only [hC] at h
  refine h.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_)
  refine mul_le_one₀ ?_ (norm_nonneg _) ?_
  · exact (T.norm_starProjection_apply_le _).trans_eq hv
  · exact (S.norm_starProjection_apply_le _).trans_eq hu

end PeriodicAcoustic.Class44
