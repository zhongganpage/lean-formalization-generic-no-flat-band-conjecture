import PeriodicAcoustic.Class44HighEnergyRank
import PeriodicAcoustic.Class41EnergyWeakOptical
import PeriodicAcoustic.ConstantTensor
import Mathlib.Analysis.Normed.Operator.Extend

/-! A single optical graph congruence transports an entire centered
residual estimate; its mass bound controls the transported forcing. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class44

open Class38 Class41

attribute [local instance] circleHaarMeasureSpace

private theorem formGraphValue_denseRange (k : Phase) : DenseRange (formGraphValue k) := by
  change Dense (Set.range (formGraphValue k))
  let V := (formGraphValue k).toLinearMap.range
  have hsub : Submodule.span ℂ (Set.range (mFourierBasis : Index → CellL2)) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact ⟨(formGraphEquiv k).symm (modeVector k n),rfl⟩
  have hc := Submodule.topologicalClosure_mono hsub
  rw [mFourierBasis.dense_span] at hc
  rw [dense_iff_closure_eq]
  change closure (V : Set CellL2) = univ
  rw [← Submodule.topologicalClosure_coe,eq_top_iff.mpr hc]
  rfl

private theorem rankOne_mode_test (k : Phase) (n : Index) (u : FormVector k) :
    weakForm (rankOneAxialField 1) (modeVector k n) u =
      ((momentum k n 0)^2 : ℂ)*inner ℂ (modeVector k n).val u.val := by
  let A (i j : Fin 3) : ℝ := if i = 0 ∧ j = 0 then 1 else 0
  have hA (i j : Fin 3) : A i j = A j i := by simp only [A,and_comm]
  have hField : (constantTensor A hA).field = rankOneAxialField 1 := by
    funext x i j
    rw [constantTensor_field]
    rfl
  rw [← hField,constantTensor_mode_test]
  simp [constantModeEnergy,A,Fin.sum_univ_three,pow_two]

/-- A bounded inverse mass comparison sends an old centered weak
residual into the usual Fourier coefficient residual. The new bound
uses that comparison once for the state and once for the test. -/
theorem exists_rankOneFourierResidual_of_graphCongruence
    {k : Phase} (A : Field) (Q W : CellL2 →L[ℂ] CellL2) (E e : ℝ)
    (N : formGraph k ≃ₗ[ℂ] formGraph k) {C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hMass : ∀ v, ‖formGraphValue k (N.symm v)‖ ≤ C*‖formGraphValue k v‖)
    (hCong : ∀ v u,
      weakForm (rankOneAxialField 1) (formGraphEquiv k (N v)) (formGraphEquiv k (N u)) +
        inner ℂ (formGraphValue k (N v)) (W (formGraphValue k (N u))) -
        (e : ℂ)*inner ℂ (formGraphValue k (N v)) (formGraphValue k (N u)) =
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
        inner ℂ (formGraphValue k v) (Q (formGraphValue k u)) -
        (E : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k u))
    {u : formGraph k} {r : CellL2} (hr : ‖r‖ ≤ L*‖formGraphValue k u‖)
    (hWeak : ∀ v : formGraph k,
      weakForm A (formGraphEquiv k v) (formGraphEquiv k u) +
        inner ℂ (formGraphValue k v) (Q (formGraphValue k u)) -
        (E : ℂ)*inner ℂ (formGraphValue k v) (formGraphValue k u) =
        inner ℂ (formGraphValue k v) r) :
    ∃ f, DiagonalResidualRow mFourierBasis (fun n => (momentum k n 0)^2) W e
      (formGraphValue k (N u)) f ∧ ‖f‖ ≤ (C^2*L)*‖formGraphValue k (N u)‖ := by
  let V := (formGraphValue k).toLinearMap
  let T := V.comp N.symm.toLinearMap
  let Y := T.extendOfNorm V
  have hTV (v : formGraph k) : ‖T v‖ ≤ C*‖V v‖ := hMass v
  have hY (v : formGraph k) : Y (V v) = T v :=
    LinearMap.extendOfNorm_eq (formGraphValue_denseRange k) ⟨C,hTV⟩ v
  have hYnorm : ‖Y‖ ≤ C := LinearMap.opNorm_extendOfNorm_le (formGraphValue_denseRange k) hC hTV
  refine ⟨Y.adjoint r,fun n => ?_,?_⟩
  · let v := (formGraphEquiv k).symm (modeVector k n)
    have hw := (hCong (N.symm v) u).trans (hWeak (N.symm v))
    rw [N.apply_symm_apply] at hw
    have hAdj : inner ℂ (V v) (Y.adjoint r) = inner ℂ (V (N.symm v)) r := by
      rw [ContinuousLinearMap.adjoint_inner_right,hY]
      rfl
    change weakForm (rankOneAxialField 1) (modeVector k n) (formGraphEquiv k (N u)) +
        inner ℂ (V v) (W (V (N u))) - (e : ℂ)*inner ℂ (V v) (V (N u)) =
      inner ℂ (V (N.symm v)) r at hw
    rw [rankOne_mode_test,← hAdj] at hw
    change ((momentum k n 0)^2 : ℂ)*inner ℂ (mFourierBasis n) (V (N u)) +
        inner ℂ (mFourierBasis n) (W (V (N u))) - (e : ℂ)*inner ℂ (mFourierBasis n) (V (N u)) =
      inner ℂ (mFourierBasis n) (Y.adjoint r) at hw
    simp only [← HilbertBasis.repr_apply_apply] at hw
    push_cast
    linear_combination hw
  · have hAdj : ‖Y.adjoint‖ = ‖Y‖ := ContinuousLinearMap.adjoint.norm_map Y
    have hState : ‖formGraphValue k u‖ ≤ C*‖formGraphValue k (N u)‖ := by
      simpa only [N.symm_apply_apply] using hMass (N u)
    calc
      _ ≤ ‖Y.adjoint‖*‖r‖ := Y.adjoint.le_opNorm r
      _ ≤ C*‖r‖ := mul_le_mul_of_nonneg_right (hAdj.trans_le hYnorm) (norm_nonneg _)
      _ ≤ C*(L*‖formGraphValue k u‖) := mul_le_mul_of_nonneg_left hr hC
      _ ≤ C*(L*(C*‖formGraphValue k (N u)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hState hL) hC
      _ = _ := by ring

end PeriodicAcoustic.Class44
