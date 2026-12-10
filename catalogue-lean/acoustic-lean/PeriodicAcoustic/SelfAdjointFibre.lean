import PeriodicAcoustic.FibreResolventSymmetry
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! The unbounded self-adjoint real Bloch fibre, recovered from its compact
inverse at energy −1. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

section InverseGraph

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse of an injective bounded operator on its range, shifted by −1. -/
def shiftedInversePMap (R : H →L[ℂ] H) (hi : Function.Injective R) : H →ₗ.[ℂ] H where
  domain := R.toLinearMap.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hi).symm.toLinearMap - R.toLinearMap.range.subtype

theorem mem_shiftedInversePMap_graph (R : H →L[ℂ] H) (hi : Function.Injective R) (x y : H) :
    (x, y) ∈ (shiftedInversePMap R hi).graph ↔ ∃ f : H, R f = x ∧ f - x = y := by
  rw [LinearPMap.mem_graph_iff]
  let e := LinearEquiv.ofInjective R.toLinearMap hi
  constructor
  · rintro ⟨d, rfl, hy⟩
    exact ⟨e.symm d, congrArg Subtype.val (e.apply_symm_apply d), hy⟩
  · rintro ⟨f, hf, hy⟩
    have hx : x ∈ R.toLinearMap.range := ⟨f, hf⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    have he : e f = ⟨x, hx⟩ := Subtype.ext hf
    change e.symm ⟨x, hx⟩ - x = y
    rwa [← he, e.symm_apply_apply]

variable [CompleteSpace H]

private theorem dense_shiftedInversePMap_domain (R : H →L[ℂ] H) (hi : Function.Injective R)
    (hs : R.toLinearMap.IsSymmetric) : Dense ((shiftedInversePMap R hi).domain : Set H) := by
  change Dense (R.toLinearMap.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hRx : R x = 0 := by
    apply ext_inner_left ℂ
    intro y
    have hsy : inner ℂ (R y) x = inner ℂ y (R x) := hs y x
    rw [← hsy, inner_zero_right]
    have h0 : inner ℂ x (R y) = 0 := (R.toLinearMap.range.mem_orthogonal' x).mp hx _ ⟨y, rfl⟩
    rw [← inner_conj_symm (R y) x, h0, map_zero]
  exact hi (hRx.trans R.map_zero.symm)

theorem isSelfAdjoint_shiftedInversePMap (R : H →L[ℂ] H) (hi : Function.Injective R)
    (hs : R.toLinearMap.IsSymmetric) : IsSelfAdjoint (shiftedInversePMap R hi) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_shiftedInversePMap_domain R hi hs)]
  ext p
  rw [Submodule.mem_adjoint_iff, mem_shiftedInversePMap_graph]
  have hsym (f g : H) : inner ℂ (R f) g = inner ℂ f (R g) := hs f g
  constructor
  · intro h
    refine ⟨p.1 + p.2, ?_, by abel⟩
    apply ext_inner_left ℂ
    intro f
    have hf := h (R f) (f - R f) ((mem_shiftedInversePMap_graph R hi _ _).mpr ⟨f, rfl, rfl⟩)
    simp only [sub_eq_zero, inner_sub_left] at hf
    rw [← hsym f (p.1 + p.2), inner_add_right]
    linear_combination (norm := abel) -hf
  · rintro ⟨g, hg, hgy⟩ a b hab
    obtain ⟨f, hf, hfb⟩ := (mem_shiftedInversePMap_graph R hi a b).mp hab
    have hp₂ : p.2 = g - R g := by rw [hg, hgy]
    have hb : b = f - R f := by rw [hf, hfb]
    rw [← hg, hp₂, ← hf, hb, inner_sub_left, inner_sub_right, hsym f g]
    abel

end InverseGraph

/-- The physical real-phase fibre operator, on the range of its inverse at
energy −1. -/
def realFibreOperator (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A a) (k : Phase) : CellL2 →ₗ.[ℂ] CellL2 :=
  shiftedInversePMap (fibreResolvent A hA a ha hell k) (fibreResolvent_injective A hA a ha hell k)

theorem realFibreOperator_isSelfAdjoint (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (k : Phase) : IsSelfAdjoint (realFibreOperator A hA a ha hell k) :=
  isSelfAdjoint_shiftedInversePMap _ _ (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (fibreResolvent_isSelfAdjoint A hA hs a ha hell k))

theorem realFibreOperator_mem_graph_iff_weak (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (x y : CellL2) :
    (x, y) ∈ (realFibreOperator A hA a ha hell k).graph ↔
      ∃ u : FormVector k, u.val = x ∧ ∀ v : FormVector k, weakForm A v u = inner ℂ v.val y := by
  rw [realFibreOperator, mem_shiftedInversePMap_graph]
  constructor
  · rintro ⟨f, hf, hfy⟩
    obtain ⟨u, hu, hw⟩ := fibreResolvent_weak_equation A hA a ha hell k f
    refine ⟨u, hu.trans hf, fun v => ?_⟩
    rw [← hfy, inner_sub_right, ← hf, ← hu, ← hw, add_sub_cancel_right]
  · rintro ⟨u, hu, hw⟩
    let f := y + x
    obtain ⟨w, rfl⟩ := (fibreChart k).surjective u
    have hp : formPencil A hA (-1) k w = (formGraphValue 0).adjoint f := by
      apply ext_inner_left ℂ
      intro v
      rw [inner_formPencil_physical, ContinuousLinearMap.adjoint_inner_right,
        ← chart_apply, ← chart_apply, hw, chart_value]
      have huv : formGraphValue 0 w = x := (chart_value k w).symm.trans hu
      simp only [huv, f, inner_add_right, Complex.ofReal_neg, Complex.ofReal_one, neg_mul,
        one_mul, sub_neg_eq_add]
    have ht (v : formGraph 0) : formPencil A hA (-1) k
        (referenceFibreInverse A hA a ha hell k v) = v := by
      exact referenceFibreInverse_right A hA a ha hell k v
    have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp
      ((isUnit_formPencil_iff_omitted A hA a ha hell (-1) k).mpr (fun h =>
        (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (present_nonneg ha.le hA hell h)))).1
    have he := hi ((ht ((formGraphValue 0).adjoint f)).trans hp.symm)
    refine ⟨f, ?_, by dsimp [f]; abel⟩
    change formGraphValue 0 (referenceFibreInverse A hA a ha hell k ((formGraphValue 0).adjoint f)) = x
    rw [he, ← chart_value k w, hu]

/-- A weak eigenvalue is precisely an eigenvalue of the unbounded real fibre. -/
theorem realFibreOperator_present_iff (A : Field) (hA : BoundedField A)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (k : Phase) (E : ℝ) :
    Present A k E ↔ ∃ x : CellL2, x ≠ 0 ∧
      (x, (E : ℂ) • x) ∈ (realFibreOperator A hA a ha hell k).graph := by
  constructor
  · rintro ⟨u, hu, hw⟩
    refine ⟨u.val, hu, (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mpr ⟨u, rfl, ?_⟩⟩
    intro v
    rw [inner_smul_right, hw v]
  · rintro ⟨x, hx, he⟩
    obtain ⟨u, hu, hw⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp he
    exact ⟨u, hu ▸ hx, fun v => by rw [hw v, inner_smul_right, hu]⟩

end PeriodicAcoustic
