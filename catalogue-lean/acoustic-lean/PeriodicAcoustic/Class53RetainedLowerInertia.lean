import PeriodicAcoustic.Class53RetainedFiniteBlock
import PeriodicAcoustic.Class53UpperRitzDensity

/-! Finite lower inertia equals the maximal negative rank of the retained
physical graph above the strict exterior diagonal cutoff. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

/-- The finite lower comparison has exactly the negative rank of the whole
retained graph. The outside diagonal must be strictly above the energy. -/
theorem finite_lower_negative_count_eq_of_retained_trials
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι)
    (F : Finset Index) (k : Phase) (E : ℝ) (N : ℕ)
    (hDiag : ∀ r ∉ F, E < constantMatrixDiagonal D.constant k r)
    (W : Submodule ℂ (formGraph k)) (hRank : Module.finrank ℂ W = N)
    (hW : ∀ u ∈ W, u ≠ 0 → (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re < 0)
    (hUpper : ∀ (U : Submodule ℂ (formGraph k)) [FiniteDimensional ℂ U],
      (∀ u ∈ U, u ≠ 0 → (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re < 0) →
      Module.finrank ℂ U ≤ N) :
    let O (j : ι) := retainedMatrixOutputs (D.factor j) F
    let hM := finiteMatrixSquareMatrix_isHermitian D k E F O
    {i | hM.eigenvalues i < 0}.ncard = N := by
  classical
  let O (j : ι) := retainedMatrixOutputs (D.factor j) F
  let M := finiteMatrixSquareMatrix D k E F O
  let hM := finiteMatrixSquareMatrix_isHermitian D k E F O
  change {i | hM.eigenvalues i < 0}.ncard = N
  have hLower : N ≤ {i | hM.eigenvalues i < 0}.ncard := by
    rw [← hRank]
    apply finrank_le_matrix_negative_count_of_trialMap hM
      ((finiteGraphCoefficients k F).comp W.subtype)
    intro x hx
    have hne : (x : formGraph k) ≠ 0 := fun h => hx (Subtype.ext h)
    exact finite_lower_quadratic_neg_of_retained_neg D F k E hDiag x (hW x x.property hne)
  let S := {i : F // hM.eigenvalues i < 0}
  let ext : (S → ℂ) →ₗ[ℂ] (F → ℂ) :=
    { toFun := fun x i => if hi : hM.eigenvalues i < 0 then x ⟨i, hi⟩ else 0
      map_add' := fun x y => funext fun i => by
        by_cases hi : hM.eigenvalues i < 0 <;> simp [hi]
      map_smul' := fun c x => funext fun i => by
        by_cases hi : hM.eigenvalues i < 0 <;> simp [hi] }
  let J₀ := (Inertia.eigenCoordinates hM).symm.toLinearMap.comp ext
  let J := (finiteGraphSynthesis k F).comp J₀
  have hJ (x : S → ℂ) (hx : x ≠ 0) :
      (inner ℂ (J x) (retainedMatrixGraphOperator D F k (-E) (J x))).re < 0 := by
    change (inner ℂ (finiteGraphSynthesis k F (J₀ x))
      (retainedMatrixGraphOperator D F k (-E) (finiteGraphSynthesis k F (J₀ x)))).re < 0
    rw [retainedMatrixGraphOperator_quadratic_synthesis]
    change (star (J₀ x) ⬝ᵥ M *ᵥ J₀ x).re < 0
    rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hM]
    have hx' : Inertia.eigenCoordinates hM (J₀ x) = ext x :=
      (Inertia.eigenCoordinates hM).apply_symm_apply _
    rw [hx']
    apply Finset.sum_neg'
    · intro i _
      by_cases hi : hM.eigenvalues i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
      · simp [ext, hi]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      refine ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos i.property ?_⟩
      simp [ext, i.property, hi]
  have hInjective : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    intro x hx
    by_contra hne
    have hneg := hJ x hne
    rw [hx, inner_zero_left, Complex.zero_re] at hneg
    exact (lt_irrefl 0) hneg
  have hRange : ∀ u ∈ J.range, u ≠ 0 →
      (inner ℂ u (retainedMatrixGraphOperator D F k (-E) u)).re < 0 := by
    rintro _ ⟨x, rfl⟩ hx
    exact hJ x (fun h => hx (h ▸ J.map_zero))
  have hDim : Module.finrank ℂ (S → ℂ) = {i | hM.eigenvalues i < 0}.ncard := by
    rw [Module.finrank_fintype_fun_eq_card, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact Fintype.card_congr (Equiv.refl S)
  have hRangeDim : Module.finrank ℂ (S → ℂ) = Module.finrank ℂ J.range :=
    (LinearEquiv.ofInjective J hInjective).finrank_eq
  exact le_antisymm (hDim.symm.trans_le (hRangeDim.trans_le (hUpper J.range hRange))) hLower

end PeriodicAcoustic.Class53

