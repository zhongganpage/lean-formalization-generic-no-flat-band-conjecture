import PeriodicAcoustic.Class65MiddleBlockTrial
import PeriodicAcoustic.Class63PositiveComparisonTrial

/-! A half-positive inertia check of the archive lower matrix supplies
the positive core input to the uniform block comparison. -/

noncomputable section

open Matrix
open scoped InnerProductSpace Matrix

namespace PeriodicAcoustic.Class65.MiddleWindowRow

open PeriodicAcoustic.Class63 PeriodicAcoustic.Class59

private theorem euclidean_annulusPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 z) (A.toEuclideanLin (WithLp.toLp 2 z)) =
      star z ⬝ᵥ A *ᵥ z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  rfl

set_option maxRecDepth 4096 in
theorem exists_literalCore_positiveGap_of_positiveCount (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (hCount : {j | 0 < (r.annulusLowerMatrix_isHermitian r.literalMiddleAnnulusCore).eigenvalues j}.ncard =
      4*r.literalMiddleAnnulusCore.card) :
    let F := r.literalMiddleAnnulusCore
    ∃ (P : Submodule ℂ (ExteriorSpace F)) (δ : ℝ), 0 < δ ∧ δ ≤ (r.pad : ℝ) ∧
      Module.finrank ℂ P = 4*F.card ∧
      ∀ u : P, δ*‖u.val‖^2 ≤ (inner ℂ u.val ((r.annulusLowerMatrix F).toEuclideanLin u.val)).re := by
  classical
  intro F
  let A := r.annulusLowerMatrix F
  let hA := r.annulusLowerMatrix_isHermitian F
  let J := AnnulusCoreIndex F
  let ν := hA.eigenvalues
  have hFields := List.all_eq_true.mp middleWindowRows_fieldsValid r hr
  have hBounds : 0 ≤ r.phaseCode ∧ r.phaseCode < 64 ∧ 0 < r.pad ∧ r.pad ≤ 23 := by
    simpa [MiddleWindowRow.fieldsValid,hInertia] using hFields
  have hPad : (0 : ℝ) < r.pad := by exact_mod_cast hBounds.2.2.1
  obtain ⟨ε,hε,L,hL,hGap⟩ := exists_positiveComparison_trial A hA
  let V := (WithLp.linearEquiv 2 ℂ (J → ℂ)).symm
  let K := V.toLinearMap.comp L
  have hK : Function.Injective K := V.injective.comp hL
  let δ := min ε (r.pad : ℝ)
  refine ⟨K.range,δ,lt_min hε hPad,min_le_right _ _,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hK,Module.finrank_fintype_fun_eq_card]
    exact (Set.fintypeCard_eq_ncard {j : J | 0 < ν j}).trans hCount
  intro u
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp u.prop
  rw [← hz]
  have hPair : inner ℂ (K z) (A.toEuclideanLin (K z)) = star (L z) ⬝ᵥ A *ᵥ (L z) :=
    euclidean_annulusPairing A (L z)
  rw [hPair]
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hGap z)

set_option maxRecDepth 4096 in
theorem exists_uniform_literalAnnulusBlockGap_of_positiveCount (r : MiddleWindowRow)
    (hr : r ∈ middleWindowRows) (hInertia : r.isAnalytic = false)
    (hCount : {j | 0 < (r.annulusLowerMatrix_isHermitian r.literalMiddleAnnulusCore).eigenvalues j}.ncard =
      4*r.literalMiddleAnnulusCore.card) :
    let F := r.literalMiddleAnnulusCore
    ∃ d > (0 : ℝ), ∀ e ∈ r.energies, ∀ T : Finset TransverseIndex, Disjoint F T →
      let C := annulusExteriorCross F T
      ∃ P : Submodule ℂ (ExteriorSpace F × ExteriorSpace T),
        Module.finrank ℂ P = 4*F.card+4*T.card ∧
        ∀ w : P, d*(‖w.val.1‖^2+‖w.val.2‖^2) ≤
          (inner ℂ w.val.1 (r.exteriorOperator e F w.val.1+C w.val.2)).re +
          (inner ℂ w.val.2 (C.adjoint w.val.1+r.exteriorOperator e T w.val.2)).re := by
  intro F
  obtain ⟨P,δ,hδ,hPad,hDim,hCore⟩ := r.exists_literalCore_positiveGap_of_positiveCount hr hInertia hCount
  refine ⟨liftSchurUniformGap δ (14 / (r.pad : ℝ)),liftSchurUniformGap_pos hδ _,fun e he T hDisj => ?_⟩
  exact r.exists_literalAnnulus_positiveBlock hr hInertia e T hDisj he P hDim δ hδ hPad hCore

end PeriodicAcoustic.Class65.MiddleWindowRow
