import PeriodicAcoustic.R030FourierFactorGraph

/-! Taking the adjoint conjugates the free chiral Fourier symbol and
takes the bounded adjoint of the lower-order term. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark030

open private modeDiagonalDomain modeDiagonalMap modeDiagonal from PeriodicAcoustic.R030FourierFactorGraph

variable {ι : Type*}

private theorem fourierFactor_formal_adjoint (d : ι → ℂ)
    (B : FourierL2 ι →L[ℂ] FourierL2 ι) :
    (fourierFactor (fun i => star (d i)) B.adjoint).IsFormalAdjoint (fourierFactor d B) := by
  intro v u
  change inner ℂ (modeDiagonalMap (fun i => star (d i)) v + B.adjoint (v : FourierL2 ι)) (u : FourierL2 ι) =
    inner ℂ (v : FourierL2 ι) (modeDiagonalMap d u + B (u : FourierL2 ι))
  rw [inner_add_left,inner_add_right,ContinuousLinearMap.adjoint_inner_left]
  congr 1
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext i
  change inner ℂ (star (d i) * v.val i) (u.val i) = inner ℂ (v.val i) (d i * u.val i)
  rw [← smul_eq_mul,← smul_eq_mul,inner_smul_left,inner_smul_right]
  simp

private theorem fourierFactor_single_graph (d : ι → ℂ)
    (B : FourierL2 ι →L[ℂ] FourierL2 ι) [DecidableEq ι] (i : ι) :
    ((lp.single 2 i 1 : FourierL2 ι), lp.single 2 i (d i) + B (lp.single 2 i 1)) ∈
      (fourierFactor d B).graph := by
  apply (fourierFactor_mem_graph_iff _ _ _ _).mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply,h]

/-- Exact maximal-domain adjoint, including the unbounded diagonal. -/
theorem fourierFactor_adjoint (d : ι → ℂ) (B : FourierL2 ι →L[ℂ] FourierL2 ι) :
    (fourierFactor d B).adjoint = fourierFactor (fun i => star (d i)) B.adjoint := by
  classical
  apply LinearPMap.eq_of_eq_graph
  apply le_antisymm
  · intro z hz
    obtain ⟨v,hv,hzv⟩ := (LinearPMap.mem_graph_iff _).mp hz
    apply (fourierFactor_mem_graph_iff _ _ _ _).mpr
    intro i
    obtain ⟨u,hu,hi⟩ := (LinearPMap.mem_graph_iff _).mp (fourierFactor_single_graph d B i)
    have h := (fourierFactor d B).adjoint_isFormalAdjoint (fourierFactor_dense d B) v u
    change inner ℂ ((fourierFactor d B).adjoint v) (u : FourierL2 ι) =
      inner ℂ (v : FourierL2 ι) ((fourierFactor d B) u) at h
    rw [hzv, hv, hu, hi, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
      lp.inner_single_right, lp.inner_single_right, lp.inner_single_right] at h
    have hc := congrArg (starRingEnd ℂ) h
    simpa [RCLike.inner_apply] using hc
  · exact LinearPMap.le_graph_of_le
      ((fourierFactor_formal_adjoint d B).symm.le_adjoint (fourierFactor_dense d B))

end PeriodicAcoustic.Remark030
