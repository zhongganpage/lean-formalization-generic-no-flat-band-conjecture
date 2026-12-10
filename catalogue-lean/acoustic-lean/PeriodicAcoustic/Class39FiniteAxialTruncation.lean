import PeriodicAcoustic.Class39ShellMatrixPhysical

/-! Finite axial truncation preserves every sufficiently short omitted lag.
The corresponding tail bound has no dependence on the number of kept rows. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Classical InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class31 Class38 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem finiteAxialTrace_comp_projectedAxialBlock
    (J : Finset ℤ) (W : AxialBlockFamily) (r m : ℤ) :
    (finiteAxialTrace J).comp ((projectedAxialBlock W r m).comp (finiteAxialTrace J)) =
      if r ∈ J ∧ m ∈ J then projectedAxialBlock W r m else 0 := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply,projectedAxialBlock]
  rw [axialL2Projection_finiteAxialTrace]
  by_cases hm : m ∈ J
  · rw [ite_eq_left hm,finiteAxialTrace_axialL2Projection]
    by_cases hr : r ∈ J <;> simp [hr,hm]
  · simp [hm]

/-- The interval padded by the largest retained displacement contains both
ends of every retained omitted block. -/
theorem finiteAxialTrace_comp_shortOmittedSum (N M : ℕ) (W : AxialBlockFamily) :
    let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
    let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let T := ∑ j ∈ S, omittedAxialLag N W j
    (finiteAxialTrace J).comp (T.comp (finiteAxialTrace J)) = T := by
  dsimp only
  let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  ext1 f
  simp only [ContinuousLinearMap.comp_apply,omittedAxialLag,sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro r hr
  have hEnds := abs_le_of_omittedAxialPair (mem_omittedAxialLagRows.mp hr)
  have habsj : |j| ≤ (M:ℤ) := abs_le.mpr (Finset.mem_Icc.mp hj)
  have hj' : r-(r-j) = j := by omega
  rw [hj'] at hEnds
  have hJ (m : ℤ) (h : |m| ≤ (N:ℤ)+|j|) : m ∈ J := by
    have hb := abs_le.mp (h.trans (show (N:ℤ)+|j| ≤ (N:ℤ)+(M:ℤ) by omega))
    exact Finset.mem_Icc.mpr ⟨by omega,hb.2⟩
  change ((finiteAxialTrace J).comp ((projectedAxialBlock W r (r-j)).comp (finiteAxialTrace J))) f =
    projectedAxialBlock W r (r-j) f
  rw [finiteAxialTrace_comp_projectedAxialBlock,ite_eq_left ⟨hJ _ hEnds.1,hJ _ hEnds.2⟩]

private theorem norm_twoSidedCompression_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (P K T : H →L[ℂ] H) (hP : ‖P‖ ≤ 1) (hT : P.comp (T.comp P) = T) :
    ‖K-P.comp (K.comp P)‖ ≤ 2*‖K-T‖ := by
  let V := K-T
  have hE : K-P.comp (K.comp P) = V-P.comp (V.comp P) := by
    ext1 f
    have ht := DFunLike.congr_fun hT f
    simp only [ContinuousLinearMap.comp_apply] at ht
    simp only [V,sub_apply,ContinuousLinearMap.comp_apply,map_sub,ht]
    abel
  have hV : ‖P.comp (V.comp P)‖ ≤ ‖V‖ := calc
    _ ≤ ‖P‖*‖V.comp P‖ := P.opNorm_comp_le _
    _ ≤ 1*(‖V.comp P‖) := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
    _ = ‖V.comp P‖ := one_mul _
    _ ≤ ‖V‖*‖P‖ := V.opNorm_comp_le P
    _ ≤ ‖V‖*1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ = _ := mul_one _
  rw [hE]
  calc
    _ ≤ ‖V‖ + ‖P.comp (V.comp P)‖ := norm_sub_le _ _
    _ ≤ ‖V‖ + ‖V‖ := add_le_add_right hV _
    _ = 2*‖V‖ := (two_mul _).symm

/-- Passing from a lag truncation to an ordinary two-sided axial projection
costs at most twice the discarded envelope. -/
theorem omittedAxialOperator_comp_trace_tail_le
    (N M : ℕ) (W : AxialBlockFamily) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hSum : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
    let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
    let K := omittedAxialOperator N W
    ‖K-(finiteAxialTrace J).comp (K.comp (finiteAxialTrace J))‖ ≤
      2*(∑' j : ↥((↑S : Set ℤ)ᶜ), e j) := by
  dsimp only
  let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
  let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
  let P := finiteAxialTrace J
  let K := omittedAxialOperator N W
  let T := ∑ j ∈ S, omittedAxialLag N W j
  have hT : P.comp (T.comp P) = T := finiteAxialTrace_comp_shortOmittedSum N M W
  have htail : ‖K-T‖ ≤ ∑' j : ↥((↑S : Set ℤ)ᶜ), e j :=
    omittedAxialOperator_tail_le N W e he hSum hW S
  exact (norm_twoSidedCompression_sub_le P K T (finiteAxialTrace_norm_le J) hT).trans
    (mul_le_mul_of_nonneg_left htail (by norm_num : (0:ℝ) ≤ 2))


theorem axialL2Projection_omittedAxialLag
    (N : ℕ) (W : AxialBlockFamily) (r j : ℤ) (f : CellL2) :
    axialL2Projection r (omittedAxialLag N W j f) =
      if IsOmittedAxialPair N r (r-j) then projectedAxialBlock W r (r-j) f else 0 := by
  simp only [omittedAxialLag,sum_apply,map_sum]
  have hterm (t : ℤ) (ht : r ≠ t) :
      axialL2Projection r (projectedAxialBlock W t (t-j) f) = 0 := by
    rw [projectedAxialBlock,ContinuousLinearMap.comp_apply,axialL2Projection_orthogonal ht]
  by_cases hr : r ∈ omittedAxialLagRows N j
  · rw [ite_eq_left (mem_omittedAxialLagRows.mp hr),Finset.sum_eq_single_of_mem r hr]
    · simp only [projectedAxialBlock,ContinuousLinearMap.comp_apply,axialL2Projection_idempotent]
    · exact fun t _ ht => hterm t ht.symm
  · rw [ite_eq_right (fun hp => hr (mem_omittedAxialLagRows.mpr hp))]
    exact Finset.sum_eq_zero fun t ht => hterm t (fun he => hr (he ▸ ht))

set_option maxHeartbeats 1000000 in
/-- The finite matrix constructed from physical blocks is exactly the
ordinary two-sided truncation of the bounded omitted operator. -/
theorem finiteOmittedAxialMatrix_eq_compression
    (N : ℕ) (J : Finset ℤ) (W : AxialBlockFamily) (e : ℤ → ℝ)
    (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    finiteOmittedAxialMatrix N J W =
      (finiteAxialTrace J).comp ((omittedAxialOperator N W).comp (finiteAxialTrace J)) := by
  ext1 f
  let P := finiteAxialTrace J
  change finiteOmittedAxialMatrix N J W f = P (omittedAxialOperator N W (P f))
  have heval (g : CellL2) : P g = ∑ r ∈ J, axialL2Projection r g := sum_apply ..
  rw [heval]
  simp only [finiteOmittedAxialMatrix,sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  have hsum : Summable (omittedAxialLag N W) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => omittedAxialLag_opNorm_le N W j (he j) (hW j)) hs).of_norm
  let A := (axialL2Projection r).comp
    (ContinuousLinearMap.apply ℂ CellL2 (P f) : (CellL2 →L[ℂ] CellL2) →L[ℂ] CellL2)
  have hA (j : ℤ) : A (omittedAxialLag N W j) =
      if IsOmittedAxialPair N r (r-j) ∧ r-j ∈ J then projectedAxialBlock W r (r-j) f else 0 := by
    change axialL2Projection r (omittedAxialLag N W j (P f)) = _
    rw [axialL2Projection_omittedAxialLag]
    by_cases ho : IsOmittedAxialPair N r (r-j)
    · rw [ite_eq_left ho]
      simp only [projectedAxialBlock,ContinuousLinearMap.comp_apply,P,axialL2Projection_finiteAxialTrace]
      by_cases hJ : r-j ∈ J <;> simp [hJ,ho]
    · simp only [ho,false_and,ite_false]
  change _ = A (∑' j, omittedAxialLag N W j)
  rw [A.map_tsum hsum]
  simp_rw [hA]
  let S := J.image (fun m => r-m)
  have hdis (j : ℤ) (hj : j ∉ S) : ¬ (IsOmittedAxialPair N r (r-j) ∧ r-j ∈ J) := by
    intro hp
    exact hj (Finset.mem_image.mpr ⟨r-j,hp.2,by omega⟩)
  rw [tsum_eq_sum (s := S) (fun j hj => ite_eq_right (hdis j hj))]
  have hinj : Set.InjOn (fun m : ℤ => r-m) ↑J := by
    intro m _ m' _ hm
    change r-m = r-m' at hm
    omega
  rw [show S = J.image (fun m => r-m) from rfl,Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro m hm
  have h : r-(r-m) = m := by omega
  rw [h]
  by_cases ho : IsOmittedAxialPair N r m <;> simp [ho,hm]

/-- The same quantitative tail bound expressed using the actual finite
matrix of retained physical coefficients. -/
theorem finiteOmittedAxialMatrix_tail_le
    (N M : ℕ) (W : AxialBlockFamily) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hs : Summable e)
    (hW : ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j) :
    let J := Finset.Icc (-(N:ℤ)-(M:ℤ)) ((N:ℤ)+(M:ℤ))
    let S := Finset.Icc (-(M:ℤ)) (M:ℤ)
    ‖omittedAxialOperator N W-finiteOmittedAxialMatrix N J W‖ ≤
      2*(∑' j : ↥((↑S : Set ℤ)ᶜ), e j) := by
  dsimp only
  rw [finiteOmittedAxialMatrix_eq_compression _ _ _ e he hs hW]
  exact omittedAxialOperator_comp_trace_tail_le N M W e he hs hW

end PeriodicAcoustic.Class39
