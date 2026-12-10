import PeriodicAcoustic.HermitianInertia

/-! Equal finite Hermitian negative counts provide matching trial and
observation maps for the infinite-dimensional comparison. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Inertia

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenbasis coordinates for a Hermitian matrix on the unweighted
finite coordinate space. -/
def eigenCoordinates {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  let p := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => ℂ)).toLinearEquiv
  p.symm.trans (hA.eigenvectorBasis.repr.toLinearEquiv.trans p)

theorem hermitian_quadratic_eq_sum_eigenCoordinates {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ A *ᵥ x).re =
      ∑ j, hA.eigenvalues j * ‖eigenCoordinates hA x j‖^2 := by
  let b := hA.eigenvectorBasis
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  let T := Matrix.toEuclideanLin A
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hf (j : ι) : T (b j) = (hA.eigenvalues j : ℂ) • b j := by
    change WithLp.toLp 2 (A *ᵥ (b j).ofLp) = (hA.eigenvalues j : ℂ) • b j
    calc
      _ = WithLp.toLp 2 (hA.eigenvalues j • (b j).ofLp) := by
        exact congrArg (WithLp.toLp 2) (hA.mulVec_eigenvectorBasis j)
      _ = _ := by
        rw [WithLp.toLp_smul,WithLp.toLp_ofLp,RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
  have hrep (j : ι) : b.repr (T y) j = (hA.eigenvalues j : ℂ) * b.repr y j := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      ← hT, hf, inner_smul_left, Complex.conj_ofReal]
  change (star x ⬝ᵥ A *ᵥ x).re = ∑ j, hA.eigenvalues j * ‖b.repr y j‖^2
  have hinner : inner ℂ y (T y) = star x ⬝ᵥ A *ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [← hinner, ← b.repr.inner_map_map]
  simp only [PiLp.inner_apply,Complex.re_sum,RCLike.inner_apply',hrep]
  apply Finset.sum_congr rfl
  intro j _
  change (conj (b.repr y j) * ((hA.eigenvalues j : ℂ) * b.repr y j)).re = _
  rw [mul_left_comm, mul_comm (conj (b.repr y j)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private def negativeExtension (d : ι → ℝ) : ({i // d i < 0} → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x i := if hi : d i < 0 then x ⟨i,hi⟩ else 0
  map_add' x y := funext fun i => by by_cases hi : d i < 0 <;> simp [hi]
  map_smul' c x := funext fun i => by by_cases hi : d i < 0 <;> simp [hi]

private def negativeObservation (d : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] ({i // d i < 0} → ℂ) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Equal negative counts pair the upper negative eigenspace with lower
negative coordinate observations. The lower finite quadratic form is
positive on the nonzero vectors annihilated by those observations. -/
theorem exists_matrix_inertia_comparisons {U L : Matrix ι ι ℂ}
    (hU : U.IsHermitian) (hL : L.IsHermitian)
    (hcount : {i | hU.eigenvalues i < 0}.ncard = {i | hL.eigenvalues i < 0}.ncard)
    (hLnonzero : ∀ i, hL.eigenvalues i ≠ 0) :
    ∃ (J : ({i // hU.eigenvalues i < 0} → ℂ) →ₗ[ℂ] (ι → ℂ))
      (O : (ι → ℂ) →ₗ[ℂ] ({i // hU.eigenvalues i < 0} → ℂ)),
      (∀ z, z ≠ 0 → (star (J z) ⬝ᵥ U *ᵥ J z).re < 0) ∧
      (∀ x, x ≠ 0 → O x = 0 → 0 < (star x ⬝ᵥ L *ᵥ x).re) := by
  classical
  have hncard (s : Set ι) [Fintype s] : s.ncard = Fintype.card s := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  let p : {i // hU.eigenvalues i < 0} ≃ {i // hL.eigenvalues i < 0} :=
    Fintype.equivOfCardEq (by
      exact (hncard {i | hU.eigenvalues i < 0}).symm.trans
        (hcount.trans (hncard {i | hL.eigenvalues i < 0})))
  let pull : ({i // hL.eigenvalues i < 0} → ℂ) →ₗ[ℂ] ({i // hU.eigenvalues i < 0} → ℂ) :=
    {toFun := fun y i => y (p i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let J := (eigenCoordinates hU).symm.toLinearMap.comp (negativeExtension hU.eigenvalues)
  let O := pull.comp ((negativeObservation hL.eigenvalues).comp (eigenCoordinates hL).toLinearMap)
  refine ⟨J,O,?_,?_⟩
  · intro z hz
    rw [hermitian_quadratic_eq_sum_eigenCoordinates hU]
    have hj : eigenCoordinates hU (J z) = negativeExtension hU.eigenvalues z :=
      (eigenCoordinates hU).apply_symm_apply _
    rw [hj]
    apply Finset.sum_neg'
    · intro i _
      by_cases hi : hU.eigenvalues i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
      · simp [negativeExtension,hi]
    · obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      refine ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos i.property ?_⟩
      simp [negativeExtension,i.property,hi]
  · intro x hx hxO
    rw [hermitian_quadratic_eq_sum_eigenCoordinates hL]
    let y := eigenCoordinates hL x
    have hy : y ≠ 0 := fun h => hx ((eigenCoordinates hL).injective (h.trans (map_zero _).symm))
    have hz (i : ι) (hi : hL.eigenvalues i < 0) : y i = 0 := by
      have h := congrFun hxO (p.symm ⟨i,hi⟩)
      change y (p (p.symm ⟨i,hi⟩)).val = 0 at h
      simpa only [Equiv.apply_symm_apply] using h
    apply Finset.sum_pos'
    · intro i _
      change 0 ≤ hL.eigenvalues i * ‖y i‖^2
      by_cases hi : hL.eigenvalues i < 0
      · simp [hz i hi]
      · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
    · obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra! h
        exact hy (funext h)
      have hi' : 0 < hL.eigenvalues i :=
        lt_of_le_of_ne (le_of_not_gt fun hn => hi (hz i hn)) (Ne.symm (hLnonzero i))
      exact ⟨i,Finset.mem_univ _,mul_pos hi' (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩

end PeriodicAcoustic.Inertia
