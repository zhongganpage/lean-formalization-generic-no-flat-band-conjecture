import PeriodicAcoustic.Class201ActiveModeProjection
import PeriodicAcoustic.Class201ScalarIncrementGap
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! The free negative reference resolvent is bounded on both the
physical mass space and the full weak graph in the same Fourier basis. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private class201ActiveMatrix_symm from PeriodicAcoustic.Class201ActiveModeProjection

private theorem norm_scalarLine_le (q : ℂ) : ‖q • (1 : ℂ →L[ℂ] ℂ)‖ ≤ ‖q‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

private def massFourierDiagonal (q : Index → ℂ) (C : ℝ) (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) :
    CellL2 →L[ℂ] CellL2 :=
  let E := (mFourierBasis (d := Fin 3)).repr
  E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.mapCLM 2 (fun n => q n • (1 : ℂ →L[ℂ] ℂ)) hC
      (fun n => (norm_scalarLine_le (q n)).trans (hq n))).comp
      E.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem massFourierDiagonal_coeff (q : Index → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) (u : CellL2) (n : Index) :
    mFourierCoeff (massFourierDiagonal q C hC hq u) n = q n * mFourierCoeff u n := by
  let E := (mFourierBasis (d := Fin 3)).repr
  let D := lp.mapCLM 2 (fun n => q n • (1 : ℂ →L[ℂ] ℂ)) hC
    (fun n => (norm_scalarLine_le (q n)).trans (hq n))
  rw [← mFourierBasis_repr, ← mFourierBasis_repr]
  change E (E.symm (D (E u))) n = q n * E u n
  rw [E.apply_symm_apply]
  rfl

private theorem massFourierDiagonal_norm (q : Index → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) :
    ‖massFourierDiagonal q C hC hq‖ ≤ C := by
  let E := (mFourierBasis (d := Fin 3)).repr
  let hD (n : Index) := (norm_scalarLine_le (q n)).trans (hq n)
  let D := lp.mapCLM 2 (fun n => q n • (1 : ℂ →L[ℂ] ℂ)) hC hD
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖E.symm (D (E u))‖ ≤ C*‖u‖
  rw [E.symm.norm_map,← E.norm_map u]
  exact D.le_of_opNorm_le (lp.norm_mapCLM_le 2 _ hC hD) (E u)

private def diagonalGraphAmbient (k : Phase) (T : CellL2 →L[ℂ] CellL2) :
    formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      T.comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem diagonalGraphAmbient_apply (k : Phase) (T : CellL2 →L[ℂ] CellL2)
    (u : formGraph k) (i : Option (Fin 3)) : diagonalGraphAmbient k T u i = T (u.val i) := rfl

private def graphFourierDiagonal (k : Phase) (q : Index → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) : formGraph k →L[ℂ] formGraph k :=
  (diagonalGraphAmbient k (massFourierDiagonal q C hC hq)).codRestrict (formGraph k)
    (fun u => (mem_formGraph k _).mpr (by
      intro j n
      rw [diagonalGraphAmbient_apply, diagonalGraphAmbient_apply, massFourierDiagonal_coeff,
        massFourierDiagonal_coeff, (mem_formGraph k _).mp u.property j n]
      ring))

private theorem graphFourierDiagonal_coords (k : Phase) (q : Index → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) (u : formGraph k) (i : Option (Fin 3)) :
    (graphFourierDiagonal k q C hC hq u).val i = massFourierDiagonal q C hC hq (u.val i) := rfl

private theorem graphFourierDiagonal_norm (k : Phase) (q : Index → ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hq : ∀ n, ‖q n‖ ≤ C) :
    ‖graphFourierDiagonal k q C hC hq‖ ≤ C := by
  let T := massFourierDiagonal q C hC hq
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  change ‖(graphFourierDiagonal k q C hC hq u).val‖^2 ≤ (C*‖u.val‖)^2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [graphFourierDiagonal_coords, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le (massFourierDiagonal_norm q hC hq) _) 2

private def freeNegativeSymbol (a b β : ℝ) (n : Index) : ℂ :=
  ((passivePanelFree a b (n 0) (n 1)+β)⁻¹ : ℝ)

private theorem freeNegativeSymbol_bound (a b : ℝ) {β : ℝ} (hβ : 0 < β) (n : Index) :
    ‖freeNegativeSymbol a b β n‖ ≤ β⁻¹ := by
  have hE : 0 ≤ passivePanelFree a b (n 0) (n 1) := by
    unfold passivePanelFree
    positivity
  have hden : 0 < passivePanelFree a b (n 0) (n 1)+β := add_pos_of_nonneg_of_pos hE hβ
  rw [freeNegativeSymbol,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hden)]
  exact (inv_le_inv₀ hden hβ).mpr (le_add_of_nonneg_left hE)

/-- Free reference resolvent at a negative energy. -/
def class201FreeNegativeMass (a b : ℝ) {β : ℝ} (hβ : 0 < β) : CellL2 →L[ℂ] CellL2 :=
  massFourierDiagonal (freeNegativeSymbol a b β) β⁻¹ (inv_nonneg.mpr hβ.le)
    (freeNegativeSymbol_bound a b hβ)

/-- The same Fourier denominator on the full physical graph. -/
def class201FreeNegativeGraph (a b : ℝ) {β : ℝ} (hβ : 0 < β) :
    formGraph (class201ActivePhase a b) →L[ℂ] formGraph (class201ActivePhase a b) :=
  graphFourierDiagonal (class201ActivePhase a b) (freeNegativeSymbol a b β) β⁻¹
    (inv_nonneg.mpr hβ.le) (freeNegativeSymbol_bound a b hβ)

theorem class201FreeNegativeMass_norm (a b : ℝ) {β : ℝ} (hβ : 0 < β) :
    ‖class201FreeNegativeMass a b hβ‖ ≤ β⁻¹ :=
  massFourierDiagonal_norm _ _ _

theorem class201FreeNegativeGraph_norm (a b : ℝ) {β : ℝ} (hβ : 0 < β) :
    ‖class201FreeNegativeGraph a b hβ‖ ≤ β⁻¹ :=
  graphFourierDiagonal_norm _ _ _ _

theorem class201FreeNegativeGraph_value (a b : ℝ) {β : ℝ} (hβ : 0 < β)
    (u : formGraph (class201ActivePhase a b)) :
    formGraphValue (class201ActivePhase a b) (class201FreeNegativeGraph a b hβ u) =
      class201FreeNegativeMass a b hβ (formGraphValue (class201ActivePhase a b) u) := rfl

/-- The reference graph inverse solves the exact free weak equation at the
negative energy, including infinitely supported inputs. -/
theorem class201FreeNegativeGraph_weak (a b : ℝ) {β : ℝ} (hβ : 0 < β)
    (v u : formGraph (class201ActivePhase a b)) :
    let k := class201ActivePhase a b
    let w := formGraphEquiv k (class201FreeNegativeGraph a b hβ u)
    weakForm class201ActiveTensor.field (formGraphEquiv k v) w +
      (β : ℂ) * inner ℂ (formGraphValue k v) w.val =
      inner ℂ (formGraphValue k v) (formGraphValue k u) := by
  let k := class201ActivePhase a b
  let w := formGraphEquiv k (class201FreeNegativeGraph a b hβ u)
  let v' := formGraphEquiv k v
  let u' := formGraphValue k u
  have hw (n : Index) : mFourierCoeff w.val n = freeNegativeSymbol a b β n*mFourierCoeff u' n := by
    change mFourierCoeff (formGraphValue k (class201FreeNegativeGraph a b hβ u)) n = _
    rw [class201FreeNegativeGraph_value]
    exact massFourierDiagonal_coeff _ _ _ _ _
  have hweak := weakForm_mode_hasSum class201ActiveTensor.boundedField v' w
  have hinner (f : CellL2) : HasSum (fun n : Index => conj (mFourierCoeff v'.val n) * mFourierCoeff f n)
      (inner ℂ v'.val f) := by
    rw [MeasureTheory.L2.inner_def]
    simpa only [RCLike.inner_apply', mul_comm] using hasSum_prod_mFourierCoeff v'.val f
  change weakForm class201ActiveTensor.field v' w + (β : ℂ)*inner ℂ v'.val w.val = inner ℂ v'.val u'
  apply HasSum.unique ((hweak.add ((hinner w.val).mul_left (β : ℂ))))
  refine (hinner u').congr_fun fun n => ?_
  have hj : weakForm class201ActiveTensor.field (modeVector k n) w =
      (passivePanelFree a b (n 0) (n 1) : ℂ) * mFourierCoeff w.val n := by
    change weakForm (constantTensor class201ActiveMatrix class201ActiveMatrix_symm).field (modeVector k n) w = _
    rw [constantTensor_mode_test, class201ActiveTensor_modeEnergy]
    rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    rfl
  rw [hj,hw,freeNegativeSymbol,Complex.ofReal_inv,Complex.ofReal_add]
  have hden : (passivePanelFree a b (n 0) (n 1) : ℂ)+β ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold passivePanelFree; positivity)
  field_simp [hden]

end PeriodicAcoustic
