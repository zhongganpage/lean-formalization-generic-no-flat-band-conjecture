import PeriodicAcoustic.Class53ResolventSelfAdjoint

/-! An exterior Fourier mode tests only the constant diagonal of the
retained Class 53 operator. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace

namespace PeriodicAcoustic.Class53

attribute [local instance] circleHaarMeasureSpace

theorem phaseGraphMode_coeff (k : Phase) (n r : Index) :
    mFourierCoeff (formGraphValue k (phaseGraphMode k n)) r = if r = n then 1 else 0 := by
  rw [phaseGraphMode_value, ← mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_apply]

private theorem inner_mFourierBasis_coeff (r : Index) (f : CellL2) :
    inner ℂ (mFourierBasis r) f = mFourierCoeff f r := by
  rw [← HilbertBasis.repr_apply_apply, mFourierBasis_repr]

private def complexConstantDiagonal (C : MaterialMatrix) (k : Phase) (r : Index) : ℂ :=
  ∑ i, ∑ j, C i j * ((momentum k r i : ℂ) * (momentum k r j : ℂ))

private theorem complexConstantDiagonal_re (C : MaterialMatrix) (k : Phase) (r : Index) :
    (complexConstantDiagonal C k r).re = constantMatrixDiagonal C k r := by
  change (complexConstantDiagonal C k r).re =
    (star (fun j => (momentum k r j : ℂ)) ⬝ᵥ
      (C *ᵥ fun j => (momentum k r j : ℂ))).re
  congr 1
  simp only [complexConstantDiagonal, dotProduct, mulVec, Pi.star_apply, Complex.star_def,
    Complex.conj_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem inner_constantMatrixGraphOperator_mode (C : MaterialMatrix) (k : Phase)
    (r : Index) (u : formGraph k) :
    inner ℂ (phaseGraphMode k r) (constantMatrixGraphOperator C k u) =
      complexConstantDiagonal C k r * mFourierCoeff (formGraphValue k u) r := by
  let w := phaseGraphMode k r
  let c := mFourierCoeff (formGraphValue k u) r
  have hCoeff (j : Fin 3) :
      mFourierCoeff (formGraphGrad k j u) r = (momentum k r j : ℂ) * c :=
    (formGraphEquiv k u).grad_coeff j r
  have hPair (i j : Fin 3) :
      inner ℂ w ((C i j) • (formGraphGrad k i).adjoint (formGraphGrad k j u)) =
        (C i j * ((momentum k r i : ℂ) * (momentum k r j : ℂ))) * c := by
    rw [inner_smul_right w ((formGraphGrad k i).adjoint (formGraphGrad k j u)) (C i j),
      ContinuousLinearMap.adjoint_inner_right]
    change C i j * inner ℂ (formGraphGrad k i (phaseGraphMode k r)) (formGraphGrad k j u) = _
    rw [phaseGraphMode_grad, inner_smul_left, Complex.conj_ofReal, inner_mFourierBasis_coeff, hCoeff]
    ring
  change inner ℂ w (constantMatrixGraphOperator C k u) = complexConstantDiagonal C k r * c
  simp only [constantMatrixGraphOperator, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    inner_sum, complexConstantDiagonal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hPair i j

private theorem inner_matrixGraphMass_mode (k : Phase) (r : Index) (u : formGraph k) :
    inner ℂ (phaseGraphMode k r) (matrixGraphMass k u) =
      mFourierCoeff (formGraphValue k u) r := by
  rw [matrixGraphMass, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    phaseGraphMode_value, inner_mFourierBasis_coeff]

private theorem project_matrixStencilGraphMap_mode_of_outside
    (L : MatrixStencil) (F : Finset Index) (k : Phase) (r : Index) (hr : r ∉ F) (i : Fin 3) :
    Class39.finiteFourierShellProjection (retainedMatrixOutputs L F)
      (matrixStencilGraphMap L k i (phaseGraphMode k r)) = 0 := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext l
  simp only [mFourierBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply,
    Class39.finiteFourierShellProjection_coeff]
  by_cases hl : l ∈ retainedMatrixOutputs L F
  · rw [ite_eq_left hl, matrixStencilGraphMap_coeff, matrixStencilRow]
    have hRet := ((mem_retainedMatrixOutputs_iff L F l).mp hl).2
    apply Finset.sum_eq_zero
    intro j _
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    have hnr : l - p.1 ≠ r := fun h => hr (h ▸ hRet p hp)
    rw [phaseGraphMode_coeff, ite_eq_right hnr, mul_zero, mul_zero]
  · rw [ite_eq_right hl]

private theorem inner_retainedMatrixSquareGraphOperator_mode_of_outside
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (F : Finset Index)
    (k : Phase) (r : Index) (hr : r ∉ F) (u : formGraph k) :
    inner ℂ (phaseGraphMode k r) (retainedMatrixSquareGraphOperator D F k u) = 0 := by
  let w := phaseGraphMode k r
  let T (s : ι) (i : Fin 3) := matrixStencilGraphMap (D.factor s) k i
  let P (s : ι) := Class39.finiteFourierShellProjection (retainedMatrixOutputs (D.factor s) F)
  have hPair (s : ι) (i : Fin 3) :
      inner ℂ w ((T s i).adjoint (P s (T s i u))) = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hProj : IsSelfAdjoint (P s) := isSelfAdjoint_starProjection _
    have h := hProj.isSymmetric (T s i w) (T s i u)
    change inner ℂ (P s (T s i w)) (T s i u) = _ at h
    have hz : P s (T s i w) = 0 :=
      project_matrixStencilGraphMap_mode_of_outside (D.factor s) F k r hr i
    rw [hz, inner_zero_left] at h
    exact h.symm
  unfold retainedMatrixSquareGraphOperator
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, inner_sum]
  apply Finset.sum_eq_zero
  intro s _
  change inner ℂ w ((D.weight s : ℂ) • ∑ i, (T s i).adjoint (P s (T s i u))) = 0
  rw [inner_smul_right w (∑ i, (T s i).adjoint (P s (T s i u))) (D.weight s : ℂ), inner_sum]
  have hz : (∑ i, inner ℂ w ((T s i).adjoint (P s (T s i u)))) = 0 :=
    Finset.sum_eq_zero fun i _ => hPair s i
  rw [hz, mul_zero]

/-- A retained weak solution has no exterior coefficient at any label where
the real constant diagonal is strictly above the tested energy. -/
theorem retainedMatrixGraphOperator_coeff_zero_of_outside
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (F : Finset Index)
    (k : Phase) (E : ℝ) (u : formGraph k) (hu : retainedMatrixGraphOperator D F k (-E) u = 0)
    (r : Index) (hr : r ∉ F) (hDiag : E < constantMatrixDiagonal D.constant k r) :
    mFourierCoeff (formGraphValue k u) r = 0 := by
  let w := phaseGraphMode k r
  let c := mFourierCoeff (formGraphValue k u) r
  have h := congrArg (inner ℂ w) hu
  change inner ℂ w (retainedMatrixGraphOperator D F k (-E) u) = inner ℂ w 0 at h
  rw [retainedMatrixGraphOperator, _root_.add_apply, _root_.add_apply, inner_add_right, inner_add_right,
    inner_constantMatrixGraphOperator_mode, inner_retainedMatrixSquareGraphOperator_mode_of_outside
      D F k r hr u, _root_.smul_apply, inner_smul_right, inner_matrixGraphMass_mode, inner_zero_right] at h
  have hz : (complexConstantDiagonal D.constant k r - (E : ℂ)) * c = 0 := by
    calc
      _ = complexConstantDiagonal D.constant k r * c + 0 + ((-E : ℝ) : ℂ) * c := by
        push_cast
        ring
      _ = 0 := h
  have hne : complexConstantDiagonal D.constant k r - (E : ℂ) ≠ 0 := by
    intro hzero
    have hre := congrArg Complex.re hzero
    rw [Complex.sub_re, complexConstantDiagonal_re, Complex.ofReal_re, Complex.zero_re] at hre
    exact (sub_pos.mpr hDiag).ne' hre
  exact (mul_eq_zero.mp hz).resolve_left hne

/-- All Fourier coefficients of a retained kernel vector are supported in
the cutoff whenever the exterior diagonal is strictly above the energy. -/
theorem retainedMatrixGraphOperator_supported_of_exterior_lt
    {ι : Type*} [Fintype ι] (D : WeightedMatrixSquares ι) (F : Finset Index)
    (k : Phase) (E : ℝ) (u : formGraph k) (hu : retainedMatrixGraphOperator D F k (-E) u = 0)
    (hDiag : ∀ r ∉ F, E < constantMatrixDiagonal D.constant k r) :
    ∀ r ∉ F, mFourierCoeff (formGraphValue k u) r = 0 :=
  fun r hr => retainedMatrixGraphOperator_coeff_zero_of_outside D F k E u hu r hr (hDiag r hr)

end PeriodicAcoustic.Class53

