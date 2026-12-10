import PeriodicAcoustic.Class52FiniteInertia
import PeriodicAcoustic.Class53FiniteMatrices

/-! The ordered finite upper form is nonsingular once its negative
count matches that of a nonsingular lower form. -/

noncomputable section

open UnitAddTorus Matrix
open scoped Matrix

namespace PeriodicAcoustic.Class53

/-- An upper Hermitian form with the same negative count as a
nonsingular ordered lower form is itself nonsingular. -/
theorem upper_eigenvalues_nonzero_of_quadratic_order_and_equal_count
    {ι : Type*} [Fintype ι] [DecidableEq ι] {L U : Matrix ι ι ℂ}
    (hL : L.IsHermitian) (hU : U.IsHermitian)
    (hord : ∀ x : ι → ℂ, (star x ⬝ᵥ L *ᵥ x).re ≤ (star x ⬝ᵥ U *ᵥ x).re)
    (hcount : {i | hU.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard)
    (hLnonzero : ∀ i : ι, hL.eigenvalues i ≠ 0) :
    ∀ i : ι, hU.eigenvalues i ≠ 0 := by
  classical
  let S : Set ι := {i | hU.eigenvalues i ≤ 0}
  let N : Set ι := {i | hL.eigenvalues i < 0}
  let ext : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun z i => if hi : hU.eigenvalues i ≤ 0 then z ⟨i, hi⟩ else 0
      map_add' := fun x y => funext fun i => by by_cases hi : hU.eigenvalues i ≤ 0 <;> simp [hi]
      map_smul' := fun c x => funext fun i => by by_cases hi : hU.eigenvalues i ≤ 0 <;> simp [hi] }
  let J := (Inertia.eigenCoordinates hU).symm.toLinearMap.comp ext
  let O : (S → ℂ) →ₗ[ℂ] (N → ℂ) :=
    LinearMap.pi fun n => (LinearMap.proj n.val).comp ((Inertia.eigenCoordinates hL).toLinearMap.comp J)
  have hJnonpos (z : S → ℂ) : (star (J z) ⬝ᵥ U *ᵥ J z).re ≤ 0 := by
    rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hU]
    have he : Inertia.eigenCoordinates hU (J z) = ext z :=
      (Inertia.eigenCoordinates hU).apply_symm_apply (ext z)
    rw [he]
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : hU.eigenvalues i ≤ 0
    · exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
    · simp [ext, hi]
  have hJinj : Function.Injective J := by
    apply (Inertia.eigenCoordinates hU).symm.injective.comp
    intro x y h
    funext i
    have hi := congrFun h i.val
    have hle : hU.eigenvalues i.val ≤ 0 := i.property
    simpa [ext, hle] using hi
  have hOinj : Function.Injective O := by
    apply (injective_iff_map_eq_zero O).mpr
    intro z hz
    by_contra hn
    let y := Inertia.eigenCoordinates hL (J z)
    have hj : J z ≠ 0 := fun h => hn (hJinj (h.trans J.map_zero.symm))
    have hy : y ≠ 0 := fun h => hj ((Inertia.eigenCoordinates hL).injective (h.trans (map_zero _).symm))
    have hzero (i : ι) (hi : hL.eigenvalues i < 0) : y i = 0 :=
      congrFun hz (⟨i, hi⟩ : N)
    have hLpos : 0 < (star (J z) ⬝ᵥ L *ᵥ J z).re := by
      rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hL]
      apply Finset.sum_pos'
      · intro i _
        change 0 ≤ hL.eigenvalues i * ‖y i‖ ^ 2
        by_cases hi : hL.eigenvalues i < 0
        · simp [hzero i hi]
        · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
      · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
          by_contra! h
          exact hy (funext h)
        have hli : 0 < hL.eigenvalues i :=
          lt_of_le_of_ne (le_of_not_gt fun hl => hi (hzero i hl)) (hLnonzero i).symm
        exact ⟨i, Finset.mem_univ _, mul_pos hli (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
    exact (not_lt_of_ge ((hord (J z)).trans (hJnonpos z))) hLpos
  have hdim := LinearMap.finrank_le_finrank_of_injective hOinj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hdim
  have hSN : S.ncard ≤ N.ncard := by
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have heq : {i | hU.eigenvalues i < 0} = S := Set.eq_of_subset_of_ncard_le
    (fun _ hi => (show hU.eigenvalues _ < 0 from hi).le) (hSN.trans_eq hcount.symm)
  intro i hi
  have himem : i ∈ S := by simp [S, hi]
  rw [← heq] at himem
  exact (show hU.eigenvalues i < 0 from himem).ne hi

/-- Keeping more output rows only increases the finite Hermitian
comparison quadratic form. -/
theorem finiteMatrixSquareMatrix_quadratic_le_of_outputs_subset {ι : Type*} [Fintype ι]
    (D : WeightedMatrixSquares ι) (k : Phase) (E : ℝ) (F : Finset Index)
    (L U : ι → Finset Index) (h : ∀ j, L j ⊆ U j) (x : F → ℂ) :
    (star x ⬝ᵥ finiteMatrixSquareMatrix D k E F L *ᵥ x).re ≤
      (star x ⬝ᵥ finiteMatrixSquareMatrix D k E F U *ᵥ x).re := by
  simp only [finiteMatrixSquareMatrix_quadratic, finiteMatrixSquareForm]
  apply add_le_add_right
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (h j)
    (fun l _ _ => mul_nonneg (D.weight_nonneg j) (Finset.sum_nonneg fun i _ => sq_nonneg _))

end PeriodicAcoustic.Class53
