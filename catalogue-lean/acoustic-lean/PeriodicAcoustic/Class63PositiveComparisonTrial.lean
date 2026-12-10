import PeriodicAcoustic.Class52FiniteInertia

/-! The positive spectral support of a fixed finite comparison yields
a quantitative lower bound on its trial vectors. -/

noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace PeriodicAcoustic.Class63

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem finiteHermitian_positiveGap (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ∃ δ > 0, ∀ i, 0 < hA.eigenvalues i → δ ≤ hA.eigenvalues i := by
  classical
  let f : ι → ℝ := fun i => if 0 < hA.eigenvalues i then (hA.eigenvalues i)⁻¹ else 0
  let S := 1+∑ i, f i
  have hf (i : ι) : 0 ≤ f i := by
    dsimp only [f]
    split_ifs with h
    · exact inv_nonneg.mpr h.le
    · exact le_rfl
  have hS : 0 < S := zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i))
  refine ⟨S⁻¹,inv_pos.mpr hS,fun i hi => ?_⟩
  have h := Finset.single_le_sum (fun (j : ι) _ => hf j) (Finset.mem_univ i)
  have hiLe : (hA.eigenvalues i)⁻¹ ≤ S := by
    rw [show (hA.eigenvalues i)⁻¹ = f i from (ite_eq_left hi).symm]
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hi) hiLe

theorem eigenCoordinates_mass_eq (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (x : ι → ℂ) :
    (∑ i, ‖Inertia.eigenCoordinates hA x i‖^2) = ‖WithLp.toLp 2 x‖^2 := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let b := hA.eigenvectorBasis
  calc
    _ = ‖b.repr v‖^2 := by rw [PiLp.norm_sq_eq_of_L2]; rfl
    _ = _ := by rw [b.repr.norm_map]

theorem hermitian_quadratic_lower_of_positive_support
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (δ : ℝ)
    (hδ : ∀ i, 0 < hA.eigenvalues i → δ ≤ hA.eigenvalues i)
    (x : ι → ℂ) (hx : ∀ i, hA.eigenvalues i ≤ 0 → Inertia.eigenCoordinates hA x i = 0) :
    δ*‖WithLp.toLp 2 x‖^2 ≤ (star x ⬝ᵥ A *ᵥ x).re := by
  rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hA,← eigenCoordinates_mass_eq A hA x,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : 0 < hA.eigenvalues i
  · exact mul_le_mul_of_nonneg_right (hδ i hi) (sq_nonneg _)
  · simp [hx i (le_of_not_gt hi)]

/-- A coordinate trial space of exactly the positive spectral
multiplicity, with a fixed positive gap on its whole image. -/
theorem exists_positiveComparison_trial (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ∃ δ > 0, ∃ J : ({i // 0 < hA.eigenvalues i} → ℂ) →ₗ[ℂ] (ι → ℂ), Function.Injective J ∧
      ∀ z, δ*‖WithLp.toLp 2 (J z)‖^2 ≤ (star (J z) ⬝ᵥ A *ᵥ J z).re := by
  classical
  obtain ⟨δ,hδ,hGap⟩ := finiteHermitian_positiveGap A hA
  let S := {i // 0 < hA.eigenvalues i}
  let ext : (S → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun z i => if h : 0 < hA.eigenvalues i then z ⟨i,h⟩ else 0
      map_add' := fun z w => funext fun i => by by_cases hi : 0 < hA.eigenvalues i <;> simp [hi]
      map_smul' := fun c z => funext fun i => by by_cases hi : 0 < hA.eigenvalues i <;> simp [hi] }
  let J := (Inertia.eigenCoordinates hA).symm.toLinearMap.comp ext
  have hExt : Function.Injective ext := by
    intro x y h
    funext j
    have hh := congrFun h j.val
    change (if hi : 0 < hA.eigenvalues j.val then x ⟨j.val,hi⟩ else 0) =
      (if hi : 0 < hA.eigenvalues j.val then y ⟨j.val,hi⟩ else 0) at hh
    simpa only [dite_eq_left j.property] using hh
  refine ⟨δ,hδ,J,(Inertia.eigenCoordinates hA).symm.injective.comp hExt,?_⟩
  intro z
  apply hermitian_quadratic_lower_of_positive_support A hA δ hGap
  intro i hi
  have he : Inertia.eigenCoordinates hA (J z) = ext z :=
    (Inertia.eigenCoordinates hA).apply_symm_apply (ext z)
  rw [he]
  exact dite_eq_right (not_lt_of_ge hi)

end PeriodicAcoustic.Class63
