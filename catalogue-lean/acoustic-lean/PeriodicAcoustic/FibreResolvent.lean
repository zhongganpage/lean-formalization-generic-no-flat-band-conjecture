import PeriodicAcoustic.FiniteFibreEnergies
import PeriodicAcoustic.PencilInvertibility
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! The compact physical solution operator at energy −1 and the Fredholm
inverse on the weak form graph at every omitted real energy. -/

noncomputable section

open MeasureTheory Set UnitAddTorus Metric
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- The embedding of the unshifted form graph into physical L² is compact. -/
theorem isCompactOperator_formGraphValue : IsCompactOperator (formGraphValue 0) := by
  apply (isCompactOperator_iff_image_closedBall_subset_compact (formGraphValue 0).toLinearMap zero_lt_one).mpr
  refine ⟨periodicEnergyBall 1 1, isCompact_periodicEnergyBall 1 1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hn : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
  have hsq : ‖u‖ ^ 2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg u) zero_le_one).mpr hn
  have he := formGraph_kinetic_norm 0 u
  rw [he] at hsq
  let v := formGraphEquiv 0 u
  have hsum := (gradient_parseval 0 v.val v.grad v.grad_coeff).summable
  change Summable (fun n => modeWeight 0 n * ‖mFourierCoeff (formGraphValue 0 u) n‖ ^ 2) at hsum
  refine (mem_periodicEnergyBall_iff 1 1 _).mpr ⟨?_, hsum, ?_⟩
  · rw [mass_eq_norm]
    have hpos : 0 ≤ kinetic 0 (mFourierCoeff (formGraphValue 0 u)) :=
      tsum_nonneg fun n => mul_nonneg (modeWeight_nonneg 0 n) (sq_nonneg _)
    exact (le_add_of_nonneg_right hpos).trans hsq
  · exact (le_add_of_nonneg_left (sq_nonneg ‖formGraphValue 0 u‖)).trans hsq

private theorem reference_isUnit (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : IsUnit (formPencil A hA (-1) k) := by
  apply (isUnit_formPencil_iff_omitted A hA a ha hell (-1) k).mpr
  intro h
  exact (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le hA hell h)

/-- The negative reference energy is invertible in the form graph. -/
def referenceFibreInverse (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : formGraph 0 ≃L[ℂ] formGraph 0 :=
  (ContinuousLinearEquiv.ofUnit (reference_isUnit A hA a ha hell k).unit).symm

theorem referenceFibreInverse_right (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (v : formGraph 0) :
    formPencil A hA (-1) k (referenceFibreInverse A hA a ha hell k v) = v := by
  rw [← (reference_isUnit A hA a ha hell k).unit_spec]
  exact (ContinuousLinearEquiv.ofUnit (reference_isUnit A hA a ha hell k).unit).apply_symm_apply _

/-- The compact physical L² solution operator for the fibre at energy −1. -/
def fibreResolvent (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : CellL2 →L[ℂ] CellL2 :=
  (formGraphValue 0).comp ((referenceFibreInverse A hA a ha hell k).toContinuousLinearMap.comp
    (formGraphValue 0).adjoint)

theorem isCompactOperator_fibreResolvent (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : IsCompactOperator (fibreResolvent A hA a ha hell k) :=
  isCompactOperator_formGraphValue.comp_clm _

/-- The physical solution operator solves the weak equation with an L²
forcing term and shift +1. -/
theorem fibreResolvent_weak_equation (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) (f : CellL2) :
    ∃ u : FormVector k, u.val = fibreResolvent A hA a ha hell k f ∧
      ∀ v : FormVector k, weakForm A v u + inner ℂ v.val u.val = inner ℂ v.val f := by
  let w := referenceFibreInverse A hA a ha hell k ((formGraphValue 0).adjoint f)
  refine ⟨fibreChart k w, chart_value k w, ?_⟩
  intro v
  obtain ⟨v, rfl⟩ := (fibreChart k).surjective v
  have h := inner_formPencil_physical A hA (-1) k v w
  have hp : formPencil A hA (-1) k w = (formGraphValue 0).adjoint f :=
    referenceFibreInverse_right A hA a ha hell k _
  rw [hp, ContinuousLinearMap.adjoint_inner_right, ← chart_apply, ← chart_apply] at h
  simpa only [chart_value, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add]
    using h.symm

end PeriodicAcoustic
