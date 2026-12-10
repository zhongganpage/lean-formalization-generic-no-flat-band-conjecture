import PeriodicAcoustic.WholeSpaceGraphHilbert
import PeriodicAcoustic.WholeSpaceEnergy
import PeriodicAcoustic.SelfAdjointFibre

/-! The whole-space Friedrichs operator with the periodic divergence-form
coefficient, constructed from its coercive inverse at energy −1. -/

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def wholeSpaceRiesz (A : Field) (hA : BoundedField A) : wholeSpaceGraph →L[ℂ] wholeSpaceGraph :=
  (∑ i, ∑ j, (wholeSpaceGraphGrad i).adjoint.comp
    ((wholeSpaceFieldEntry A hA i j).comp (wholeSpaceGraphGrad j))) +
    wholeSpaceGraphValue.adjoint.comp wholeSpaceGraphValue

private theorem inner_wholeSpaceRiesz (A : Field) (hA : BoundedField A) (v u : wholeSpaceGraph) :
    inner ℂ v (wholeSpaceRiesz A hA u) = wholeSpaceEnergyForm A hA (wholeSpaceGraphData v) (wholeSpaceGraphData u) +
      inner ℂ (wholeSpaceGraphValue v) (wholeSpaceGraphValue u) := by
  simp only [wholeSpaceRiesz, add_apply, sum_apply, ContinuousLinearMap.comp_apply, inner_add_right, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, wholeSpaceEnergyForm, wholeSpaceWeakPairing,
    Complex.ofReal_zero, zero_mul, sub_zero, wholeSpaceGraphData_some]

private theorem wholeSpaceRiesz_coercive (A : Field) (hA : BoundedField A) (a : ℝ) (hell : RealElliptic A a) :
    ComplexCoercive (wholeSpaceRiesz A hA) (min a 1) := by
  intro u
  have hf := wholeSpaceEnergyForm_floor A hA hell (wholeSpaceGraphData u)
  simp only [wholeSpaceGraphData_some] at hf
  rw [inner_wholeSpaceRiesz, Complex.add_re, wholeSpaceGraph_norm_sq, mul_add]
  have hsum : 0 ≤ ∑ j, ‖wholeSpaceGraphGrad j u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left a (1 : ℝ)) hsum
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right a (1 : ℝ)) (sq_nonneg ‖wholeSpaceGraphValue u‖)
  simp only [one_mul] at h₂
  have hr : (inner ℂ (wholeSpaceGraphValue u) (wholeSpaceGraphValue u)).re = ‖wholeSpaceGraphValue u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [hr]
  linarith only [hf, h₁, h₂]

private def wholeSpaceReferenceEquiv (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) : wholeSpaceGraph ≃L[ℂ] wholeSpaceGraph :=
  (wholeSpaceRiesz_coercive A hA a hell).equiv (lt_min ha zero_lt_one)

/-- The bounded whole-space solution operator at energy −1. -/
def wholeSpaceResolvent (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) : WholeSpaceL2 →L[ℂ] WholeSpaceL2 :=
  wholeSpaceGraphValue.comp ((wholeSpaceReferenceEquiv A hA a ha hell).symm.toContinuousLinearMap.comp
    wholeSpaceGraphValue.adjoint)

theorem wholeSpaceResolvent_weak_equation (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (f : WholeSpaceL2) :
    ∃ u : wholeSpaceGraph, wholeSpaceGraphValue u = wholeSpaceResolvent A hA a ha hell f ∧
      ∀ v : wholeSpaceGraph, wholeSpaceEnergyForm A hA (wholeSpaceGraphData v) (wholeSpaceGraphData u) +
        inner ℂ (wholeSpaceGraphValue v) (wholeSpaceGraphValue u) = inner ℂ (wholeSpaceGraphValue v) f := by
  let J := wholeSpaceReferenceEquiv A hA a ha hell
  let u := J.symm (wholeSpaceGraphValue.adjoint f)
  refine ⟨u, rfl, fun v => ?_⟩
  have hJu : wholeSpaceRiesz A hA u = wholeSpaceGraphValue.adjoint f := J.apply_symm_apply _
  rw [← inner_wholeSpaceRiesz, hJu, ContinuousLinearMap.adjoint_inner_right]

theorem wholeSpaceResolvent_unique (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (f : WholeSpaceL2) (u : wholeSpaceGraph)
    (hu : ∀ v : wholeSpaceGraph, wholeSpaceWeakPairing A hA (-1) (wholeSpaceGraphData v) (wholeSpaceGraphData u) =
      inner ℂ (wholeSpaceGraphValue v) f) :
    wholeSpaceGraphValue u = wholeSpaceResolvent A hA a ha hell f := by
  let J := wholeSpaceReferenceEquiv A hA a ha hell
  have hJ : J u = wholeSpaceGraphValue.adjoint f := by
    apply ext_inner_left ℂ
    intro v
    change inner ℂ v (wholeSpaceRiesz A hA u) = _
    rw [inner_wholeSpaceRiesz, ContinuousLinearMap.adjoint_inner_right, ← hu v,
      wholeSpaceWeakPairing_eq_energyForm]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, sub_neg_eq_add, wholeSpaceGraphData_none]
  change wholeSpaceGraphValue u = wholeSpaceGraphValue (J.symm (wholeSpaceGraphValue.adjoint f))
  rw [← hJ, J.symm_apply_apply]

theorem wholeSpaceResolvent_symmetric (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) :
    (wholeSpaceResolvent A hA a ha hell).toLinearMap.IsSymmetric := by
  intro f g
  obtain ⟨u, hu, hwu⟩ := wholeSpaceResolvent_weak_equation A hA a ha hell f
  obtain ⟨v, hv, hwv⟩ := wholeSpaceResolvent_weak_equation A hA a ha hell g
  have h := congrArg (conj : ℂ → ℂ) (hwu v)
  rw [map_add, wholeSpaceEnergyForm_conjugate A hA hs, inner_conj_symm, inner_conj_symm] at h
  change inner ℂ (wholeSpaceResolvent A hA a ha hell f) g =
    inner ℂ f (wholeSpaceResolvent A hA a ha hell g)
  rw [← hu, ← hv]
  exact (hwv u).symm.trans h

theorem wholeSpaceResolvent_injective (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) : Function.Injective (wholeSpaceResolvent A hA a ha hell) := by
  intro f g h
  have he := (wholeSpaceReferenceEquiv A hA a ha hell).symm.injective (wholeSpaceGraphValue_injective h)
  have hzero : wholeSpaceGraphValue.adjoint (f - g) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  have ht (x : WholeSpaceL2) : inner ℂ x (f - g) = 0 := by
    refine wholeSpaceGraphValue_denseRange.induction_on x
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (fun u => ?_)
    rw [← ContinuousLinearMap.adjoint_inner_right, hzero, inner_zero_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (ht (f - g)))

/-- The Euclidean self-adjoint realization of the lifted divergence-form
operator. Its graph is characterized below by the weak differential equation. -/
def wholeSpaceOperator (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) : WholeSpaceL2 →ₗ.[ℂ] WholeSpaceL2 :=
  shiftedInversePMap (wholeSpaceResolvent A hA a ha hell) (wholeSpaceResolvent_injective A hA a ha hell)

theorem wholeSpaceOperator_isSelfAdjoint (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) :
    IsSelfAdjoint (wholeSpaceOperator A hA a ha hell) :=
  isSelfAdjoint_shiftedInversePMap _ _ (wholeSpaceResolvent_symmetric A hA hs a ha hell)

theorem wholeSpaceOperator_mem_graph_iff_weak (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (x y : WholeSpaceL2) :
    (x,y) ∈ (wholeSpaceOperator A hA a ha hell).graph ↔
      ∃ u : wholeSpaceGraph, wholeSpaceGraphValue u = x ∧ ∀ v : wholeSpaceGraph,
        wholeSpaceEnergyForm A hA (wholeSpaceGraphData v) (wholeSpaceGraphData u) = inner ℂ (wholeSpaceGraphValue v) y := by
  rw [wholeSpaceOperator, mem_shiftedInversePMap_graph]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hwu⟩ := wholeSpaceResolvent_weak_equation A hA a ha hell f
    refine ⟨u, hu.trans hf, fun v => ?_⟩
    rw [inner_sub_right, ← hf, ← hu, ← hwu, add_sub_cancel_right]
  · rintro ⟨u, hu, hwu⟩
    let f := y + x
    let J := wholeSpaceReferenceEquiv A hA a ha hell
    have hJu : J u = wholeSpaceGraphValue.adjoint f := by
      apply ext_inner_left ℂ
      intro v
      change inner ℂ v (wholeSpaceRiesz A hA u) = _
      rw [inner_wholeSpaceRiesz, ContinuousLinearMap.adjoint_inner_right, hwu, hu, show f = y + x from rfl,
        inner_add_right]
    refine ⟨f, ?_, by dsimp [f]; abel⟩
    change wholeSpaceGraphValue (J.symm (wholeSpaceGraphValue.adjoint f)) = x
    rw [← hJu, J.symm_apply_apply, hu]

/-- The whole-space form eigenvalue equation agrees with the operator graph. -/
theorem wholeSpaceOperator_present_iff (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) :
    WholeSpaceWeakPresent A hA E ↔ ∃ x : WholeSpaceL2, x ≠ 0 ∧
      (x, (E : ℂ) • x) ∈ (wholeSpaceOperator A hA a ha hell).graph := by
  constructor
  · rintro ⟨F, hF, hx, htest⟩
    let u := wholeSpaceGraphOfData F hF
    have hu : wholeSpaceGraphValue u = F none := rfl
    refine ⟨F none, hx, (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hell _ _).mpr ⟨u, hu, fun v => ?_⟩⟩
    have hv := htest (wholeSpaceGraphData v) (wholeSpaceGraphData_mem v)
    rw [wholeSpaceWeakPairing_eq_energyForm, ← wholeSpaceGraphData_ofData F hF, sub_eq_zero] at hv
    rw [inner_smul_right, ← hu]
    exact hv
  · rintro ⟨x, hx, hker⟩
    obtain ⟨u, hu, htest⟩ := (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hell _ _).mp hker
    refine ⟨wholeSpaceGraphData u, wholeSpaceGraphData_mem u, ?_, fun G hG => ?_⟩
    · simpa only [wholeSpaceGraphData_none, hu] using hx
    · let v := wholeSpaceGraphOfData G hG
      have hv := htest v
      rw [wholeSpaceWeakPairing_eq_energyForm, ← wholeSpaceGraphData_ofData G hG, hv, inner_smul_right,
        wholeSpaceGraphData_none, wholeSpaceGraphData_none, hu, sub_self]

end PeriodicAcoustic
