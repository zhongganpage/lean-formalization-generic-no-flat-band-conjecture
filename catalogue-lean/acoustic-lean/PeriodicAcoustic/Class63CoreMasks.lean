import PeriodicAcoustic.Class63CorePreconditioning

/-! The actual finite transverse masks on the four-row core converge
strongly as the finite set of labels exhausts the lattice. -/

noncomputable section

open Filter
open scoped BigOperators Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class63

open Class56 Class59

def coreMask (F : Finset TransverseIndex) : CoreTransverseRows →L[ℂ] CoreTransverseRows :=
  coreDiagonal (fun m => if m ∈ F then 1 else 0) (fun m => by split <;> norm_num)

theorem coreMask_apply (F : Finset TransverseIndex) (u : CoreTransverseRows)
    (i : Fin 4) (m : TransverseIndex) :
    coreMask F u i m = if m ∈ F then u i m else 0 := by
  rw [coreMask,coreDiagonal_apply]
  by_cases hm : m ∈ F <;> simp [hm]

theorem coreMask_norm_le (F : Finset TransverseIndex) : ‖coreMask F‖ ≤ 1 :=
  coreDiagonal_norm_le _ _

theorem coreMask_idempotent (F : Finset TransverseIndex) :
    (coreMask F).comp (coreMask F) = coreMask F := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply lp.ext
  funext m
  simp only [ContinuousLinearMap.comp_apply,coreMask_apply]
  by_cases hm : m ∈ F <;> simp [hm]

theorem coreMask_selfAdjoint (F : Finset TransverseIndex) : IsSelfAdjoint (coreMask F) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change inner ℂ (coreMask F u) v = inner ℂ u (coreMask F v)
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro m
  simp only [coreMask_apply]
  by_cases hm : m ∈ F <;> simp [hm]

theorem coreMask_comm_coreDiagonal (F : Finset TransverseIndex)
    (w : TransverseIndex → ℝ) (h : ∀ m, |w m| ≤ 1) :
    (coreMask F).comp (coreDiagonal w h) = (coreDiagonal w h).comp (coreMask F) := by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply lp.ext
  funext m
  simp only [ContinuousLinearMap.comp_apply,coreMask_apply,coreDiagonal_apply]
  by_cases hm : m ∈ F <;> simp [hm]

private theorem coreMask_eq_finite_sum (F : Finset TransverseIndex) (u : CoreTransverseRows)
    (i : Fin 4) : coreMask F u i = ∑ m ∈ F, lp.single 2 m (u i m) := by
  ext m
  rw [coreMask_apply,lp.coeFn_sum,Finset.sum_apply]
  by_cases hm : m ∈ F
  · rw [ite_eq_left hm,Finset.sum_eq_single_of_mem m hm]
    · simp [lp.single_apply]
    · intro k _ hk
      simp [lp.single_apply,Pi.single_eq_of_ne hk.symm]
  · rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hmk : m ≠ k := fun he => hm (he.symm ▸ hk)
    simp [lp.single_apply,Pi.single_eq_of_ne hmk]

/-- Strong convergence on the whole four-row value space. -/
theorem tendsto_coreMask (u : CoreTransverseRows) :
    Tendsto (fun F : Finset TransverseIndex => coreMask F u) atTop (𝓝 u) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => TransverseBlockL2 ℂ)
  have h (i : Fin 4) :
      Tendsto (fun F : Finset TransverseIndex => (e (coreMask F u)) i) atTop (𝓝 (e u i)) := by
    change Tendsto (fun F : Finset TransverseIndex => coreMask F u i) atTop (𝓝 (u i))
    simp_rw [coreMask_eq_finite_sum]
    exact (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (u i))
  have h' := e.symm.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)
  simpa only [Function.comp_def,e.symm_apply_apply] using h'

end PeriodicAcoustic.Class63
