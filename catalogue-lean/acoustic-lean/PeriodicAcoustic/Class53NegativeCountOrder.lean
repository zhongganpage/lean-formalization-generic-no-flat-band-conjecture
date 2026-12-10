import PeriodicAcoustic.Class53UpperRitzDensity

/-! Monotonicity of finite Hermitian negative inertia under quadratic order. -/

noncomputable section

open Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class53

/-- A smaller Hermitian form has at least as many strictly negative
eigenvalues as the larger one. Either form may have zero eigenvalues. -/
theorem matrix_negative_count_le_of_quadratic_order
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L U : Matrix ι ι ℂ}
    (hL : L.IsHermitian) (hU : U.IsHermitian)
    (hord : ∀ x : ι → ℂ, (star x ⬝ᵥ L *ᵥ x).re ≤ (star x ⬝ᵥ U *ᵥ x).re) :
    {i | hU.eigenvalues i < 0}.ncard ≤ {i | hL.eigenvalues i < 0}.ncard := by
  classical
  let S : Set ι := {i | hU.eigenvalues i < 0}
  let ext : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun z i => if hi : hU.eigenvalues i < 0 then z ⟨i, hi⟩ else 0
      map_add' := fun x y => funext fun i => by by_cases hi : hU.eigenvalues i < 0 <;> simp [hi]
      map_smul' := fun c x => funext fun i => by by_cases hi : hU.eigenvalues i < 0 <;> simp [hi] }
  let J := (Inertia.eigenCoordinates hU).symm.toLinearMap.comp ext
  have hneg (z : S → ℂ) (hz : z ≠ 0) : (star (J z) ⬝ᵥ U *ᵥ J z).re < 0 := by
    rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hU]
    have hJ : Inertia.eigenCoordinates hU (J z) = ext z :=
      (Inertia.eigenCoordinates hU).apply_symm_apply (ext z)
    rw [hJ]
    apply Finset.sum_neg'
    · intro i _
      by_cases hi : hU.eigenvalues i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
      · simp [ext, hi]
    · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      have hi' : hU.eigenvalues i.val < 0 := i.property
      refine ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos hi' ?_⟩
      change 0 < ‖(if h : hU.eigenvalues i.val < 0 then z ⟨i.val, h⟩ else 0)‖ ^ 2
      rw [dite_eq_left hi']
      exact sq_pos_of_pos (norm_pos_iff.mpr hi)
  have hdim := finrank_le_matrix_negative_count_of_trialMap hL J
    (fun z hz => (hord (J z)).trans_lt (hneg z hz))
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  rw [show {i | hU.eigenvalues i < 0} = S from rfl, Set.ncard_eq_toFinset_card',
    Set.toFinset_card]
  exact hdim

end PeriodicAcoustic.Class53
