import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Finite eigenvalue comparison in the common Hilbert norm, with
an additive Rayleigh bound. This is the finite min--max step used by
the layered transverse phase argument. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Class37

private def initialCoordinateEmbedding {k n : ℕ} (_hk : k ≤ n) :
    (Fin k → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun f := WithLp.toLp 2 (fun j => if h : (j : ℕ) < k then f ⟨j,h⟩ else 0)
  map_add' f g := by
    ext j
    by_cases hj : (j : ℕ) < k <;> simp [hj]
  map_smul' c f := by
    ext j
    by_cases hj : (j : ℕ) < k <;> simp [hj]

private theorem initialCoordinateEmbedding_injective {k n : ℕ} (hk : k ≤ n) :
    Function.Injective (initialCoordinateEmbedding hk) := by
  intro f g h
  funext j
  have hj := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z (j.castLE hk)) h
  simpa [initialCoordinateEmbedding,j.isLt] using hj

private def initialCoordinateRestriction {k n : ℕ} (hk : k ≤ n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin k → ℂ) where
  toFun f j := f (j.castLE hk)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {n : ℕ}

omit [FiniteDimensional ℂ V] in
private theorem exists_vector_with_initial_final_support
    (b c : OrthonormalBasis (Fin n) ℂ V) (i : Fin n) :
    ∃ u : V, u ≠ 0 ∧ (∀ j > i, b.repr u j = 0) ∧ (∀ j < i, c.repr u j = 0) := by
  let A := b.repr.symm.toLinearMap.comp (initialCoordinateEmbedding (Nat.succ_le_of_lt i.isLt))
  let B := (initialCoordinateRestriction i.isLt.le).comp c.repr.toLinearMap
  have hinj : Function.Injective A :=
    b.repr.symm.injective.comp (initialCoordinateEmbedding_injective _)
  have hker : LinearMap.ker (B.comp A) ≠ ⊥ := by
    rw [Ne,LinearMap.ker_eq_bot]
    intro h
    have hp := LinearMap.finrank_le_finrank_of_injective h
    simp at hp
  obtain ⟨x,hx,hx₀⟩ := (LinearMap.ker (B.comp A)).ne_bot_iff.mp hker
  refine ⟨A x,fun h => hx₀ (hinj (h.trans A.map_zero.symm)),?_,?_⟩
  · intro j hj
    have hnot : ¬ (j : ℕ) < (i : ℕ)+1 := by omega
    change b.repr (b.repr.symm (initialCoordinateEmbedding _ x)) j = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact dite_eq_right hnot
  · intro j hj
    have hh := congrFun (LinearMap.mem_ker.mp hx) (⟨j,hj⟩ : Fin (i : ℕ))
    exact hh

private theorem re_inner_apply_eq_sum
    (A : V →ₗ[ℂ] V) (hA : A.IsSymmetric) (hn : Module.finrank ℂ V = n) (u : V) :
    (inner ℂ u (A u)).re =
      ∑ j, hA.eigenvalues hn j * ‖(hA.eigenvectorBasis hn).repr u j‖^2 := by
  let b := hA.eigenvectorBasis hn
  rw [← b.repr.inner_map_map]
  simp only [PiLp.inner_apply,Complex.re_sum,RCLike.inner_apply']
  apply Finset.sum_congr rfl
  intro j _
  rw [hA.eigenvectorBasis_apply_self_apply hn u j]
  change ((starRingEnd ℂ) (b.repr u j)*(↑(hA.eigenvalues hn j)*(b.repr u j))).re =
    hA.eigenvalues hn j*‖b.repr u j‖^2
  have hz : b.repr u j * (starRingEnd ℂ) (b.repr u j) = ((‖b.repr u j‖^2 : ℝ) : ℂ) := by
    simpa only [Complex.normSq_eq_norm_sq] using Complex.mul_conj (b.repr u j)
  rw [mul_left_comm,mul_comm ((starRingEnd ℂ) (b.repr u j)) (b.repr u j),hz]
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

/-- Ordered eigenvalues of two finite Hermitian operators are compared by
a quadratic-form bound with an arbitrary additive constant (c). -/
theorem eigenvalue_add_le_of_re_inner_le
    (A B : V →ₗ[ℂ] V) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hn : Module.finrank ℂ V = n) (c : ℝ)
    (hle : ∀ u : V, (inner ℂ u (A u)).re + c*‖u‖^2 ≤ (inner ℂ u (B u)).re)
    (i : Fin n) : hA.eigenvalues hn i+c ≤ hB.eigenvalues hn i := by
  obtain ⟨u,hu,huA,huB⟩ := exists_vector_with_initial_final_support
    (hA.eigenvectorBasis hn) (hB.eigenvectorBasis hn) i
  have hlo : hA.eigenvalues hn i*‖u‖^2 ≤ (inner ℂ u (A u)).re := by
    conv_lhs => rw [← (hA.eigenvectorBasis hn).repr.norm_map u,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    rw [re_inner_apply_eq_sum A hA hn u]
    apply Finset.sum_le_sum
    intro j _
    rcases le_or_gt j i with hji|hij
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hji) (sq_nonneg _)
    · simp [huA j hij]
  have hhi : (inner ℂ u (B u)).re ≤ hB.eigenvalues hn i*‖u‖^2 := by
    conv_rhs => rw [← (hB.eigenvectorBasis hn).repr.norm_map u,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    rw [re_inner_apply_eq_sum B hB hn u]
    apply Finset.sum_le_sum
    intro j _
    rcases le_or_gt i j with hij|hji
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone hn hij) (sq_nonneg _)
    · simp [huB j hji]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hu))
  rw [add_mul]
  exact (add_le_add hlo le_rfl).trans ((hle u).trans hhi)

end PeriodicAcoustic.Class37

