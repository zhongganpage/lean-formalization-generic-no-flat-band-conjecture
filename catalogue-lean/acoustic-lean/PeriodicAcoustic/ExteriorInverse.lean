import PeriodicAcoustic.CoerciveInverse
import PeriodicAcoustic.ExteriorCoercivity
import PeriodicAcoustic.FieldMultiplier
import PeriodicAcoustic.FormHilbert
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The Riesz operator of the shifted form on the real-phase exterior Hilbert
space. The inverse acts on that Hilbert space via the Riesz identification. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def exteriorValue (k : Phase) (S : Finset Index) : exteriorGraph k S →L[ℂ] CellL2 :=
  (formGraphValue k).comp (exteriorGraph k S).subtypeL

private def exteriorGrad (k : Phase) (S : Finset Index) (j : Fin 3) :
    exteriorGraph k S →L[ℂ] CellL2 :=
  (formGraphGrad k j).comp (exteriorGraph k S).subtypeL

private def representedShift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Field) (hA : BoundedField A)
    (V : H →L[ℂ] CellL2) (G : Fin 3 → H →L[ℂ] CellL2) (E : ℝ) : H →L[ℂ] H :=
  (∑ i, ∑ j, (G i).adjoint.comp ((fieldEntryCLM A hA i j).comp (G j))) -
    (E : ℂ) • V.adjoint.comp V

private theorem inner_representedShift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : Field) (hA : BoundedField A)
    (V : H →L[ℂ] CellL2) (G : Fin 3 → H →L[ℂ] CellL2) (E : ℝ) (v u : H) :
    inner ℂ v (representedShift A hA V G E u) =
      (∑ i, ∑ j, inner ℂ (G i v) (fieldEntryCLM A hA i j (G j u))) -
        (E : ℂ) * inner ℂ (V v) (V u) := by
  simp only [representedShift, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, inner_sub_right, inner_sum, ContinuousLinearMap.adjoint_inner_right]
  rw [inner_smul_right v _ (E : ℂ), ContinuousLinearMap.adjoint_inner_right]

/-- Riesz operator of the exterior weak form minus the physical energy. -/
def exteriorShift (A : Field) (hA : BoundedField A) (k : Phase) (S : Finset Index) (E : ℝ) :
    exteriorGraph k S →L[ℂ] exteriorGraph k S :=
  representedShift (H := exteriorGraph k S) A hA (exteriorValue k S) (exteriorGrad k S) E

set_option maxHeartbeats 1500000 in
theorem inner_exteriorShift (A : Field) (hA : BoundedField A) (k : Phase) (S : Finset Index)
    (E : ℝ) (v u : exteriorGraph k S) :
    inner ℂ v (exteriorShift A hA k S E u) =
      weakForm A (formGraphEquiv k v.1) (formGraphEquiv k u.1) -
        (E : ℂ) * inner ℂ (formGraphEquiv k v.1).val (formGraphEquiv k u.1).val := by
  rw [weakForm_eq_fieldEntryCLM A hA]
  have hval (p : exteriorGraph k S) : exteriorValue k S p = (formGraphEquiv k p.1).val := rfl
  have hgrad (j : Fin 3) (p : exteriorGraph k S) :
      exteriorGrad k S j p = (formGraphEquiv k p.1).grad j := rfl
  have h := inner_representedShift (H := exteriorGraph k S) A hA
    (exteriorValue k S) (exteriorGrad k S) E v u
  simpa only [exteriorShift, hval, hgrad] using h

private theorem exterior_norm_eq_energy (k : Phase) (S : Finset Index) (u : exteriorGraph k S) :
    ‖u‖^2 = ‖(formGraphEquiv k u.1).val‖^2 +
      kinetic k (mFourierCoeff (formGraphEquiv k u.1).val) := by
  let f := formGraphEquiv k u.1
  change ‖u.1‖^2 = _
  rw [formGraph_norm_sq]
  have hg := gradient_parseval k f.val f.grad f.grad_coeff
  have hgrad : kinetic k (mFourierCoeff f.val) = ∑ j, ‖f.grad j‖^2 := by
    rw [kinetic, hg.tsum_eq]
    exact Finset.sum_congr rfl (fun j _ =>
      (mass_fourierCoeff (f.grad j)).symm.trans (mass_eq_norm (f.grad j)))
  rw [hgrad]

theorem exteriorShift_coercive (A : Field) (hA : BoundedField A) (k : Phase) (S : Finset Index)
    {a E w c : ℝ} (hell : RealElliptic A a) (hw : ∀ n ∉ S, w ≤ modeWeight k n)
    (hca : c ≤ a) (hcE : E + c ≤ (a - c) * w) :
    ComplexCoercive (H := exteriorGraph k S) (exteriorShift A hA k S E) c := by
  intro u
  let f := formGraphEquiv k u.1
  rw [inner_exteriorShift, exterior_norm_eq_energy]
  change c * (‖f.val‖^2 + kinetic k (mFourierCoeff f.val)) ≤
    (weakForm A f f - (E : ℂ) * inner ℂ f.val f.val).re
  have hnorm : (inner ℂ f.val f.val).re = ‖f.val‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) f.val).symm
  simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hnorm] using
    exterior_graph_coercivity hA hell S hw hca hcE f ((mem_exteriorGraph k S u.1).mp u.2)

/-- Strict coercivity gives an inverse with norm at most the reciprocal
coercivity constant, for the actual physical exterior Riesz operator. -/
theorem exteriorShift_invertible (A : Field) (hA : BoundedField A) (k : Phase) (S : Finset Index)
    {a E w c : ℝ} (hell : RealElliptic A a) (hw : ∀ n ∉ S, w ≤ modeWeight k n)
    (hc : 0 < c) (hca : c ≤ a) (hcE : E + c ≤ (a - c) * w) :
    ∃ B : exteriorGraph k S ≃L[ℂ] exteriorGraph k S,
      B.toContinuousLinearMap = exteriorShift A hA k S E ∧
        ‖B.symm.toContinuousLinearMap‖ ≤ c⁻¹ := by
  have h := exteriorShift_coercive A hA k S hell hw hca hcE
  exact ⟨h.equiv hc, rfl, h.norm_inverse_le hc⟩

end PeriodicAcoustic
