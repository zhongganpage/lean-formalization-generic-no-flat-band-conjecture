import PeriodicAcoustic.Class201NegativeBlocks
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Parseval on the exact active decomposition and the scalar pencil on
each physical sector. -/

noncomputable section

open Set Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

open private class201ActiveIndex class201_activeSubspace_mem class201_activeProjection_orthogonal
  cellL2_ext_coeff from PeriodicAcoustic.Class201ActiveModeProjection
open private activeProjection passivePotential_nonneg passiveLevel_nonneg passivePotential_depends
  from PeriodicAcoustic.Class201NegativeBlocks

private theorem activeProjection_coeff (j : Class201ActiveLabel) (f : CellL2) (n : Index) :
    mFourierCoeff (activeProjection j f) n =
      if PanelLabelMode (passiveExcept 2) (class201ActiveIndex j) n then mFourierCoeff f n else 0 :=
  panelLabelL2_coeff _ _ _ _

private theorem activeProjection_idempotent (j : Class201ActiveLabel) (f : CellL2) :
    activeProjection j (activeProjection j f) = activeProjection j f := panelLabelL2_idempotent _ _ _

private theorem activeProjection_proj_zero {i j : Class201ActiveLabel} (hij : i ≠ j) (f : CellL2) :
    activeProjection i (activeProjection j f) = 0 :=
  class201_activeProjection_orthogonal hij
    ⟨activeProjection j f, (class201_activeSubspace_mem _ _).mpr (activeProjection_idempotent _ _)⟩

private theorem activeProjection_ext {f g : CellL2} (h : ∀ j, activeProjection j f = activeProjection j g) :
    f = g := by
  apply cellL2_ext_coeff
  intro n
  have hn : PanelLabelMode (passiveExcept 2) (class201ActiveIndex (n 0,n 1)) n := by
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact ((mem_passiveExcept.mp hi) rfl).elim
  have h' := congrArg (fun u : CellL2 => mFourierCoeff u n) (h (n 0,n 1))
  simpa only [activeProjection_coeff,ite_eq_left hn] using h'

private theorem activeProjection_eq_repr (j : Class201ActiveLabel) (f : CellL2) :
    activeProjection j f = (class201_activeHilbertSum.linearIsometryEquiv f j).val := by
  let e := class201_activeHilbertSum.linearIsometryEquiv
  have hs := class201_activeHilbertSum.hasSum_linearIsometryEquiv_symm (e f)
  have hs' := (activeProjection j).hasSum hs
  change HasSum (fun i => activeProjection j (e f i).val) (activeProjection j (e.symm (e f))) at hs'
  rw [e.symm_apply_apply] at hs'
  refine (hs'.unique (hasSum_single j fun i hi => class201_activeProjection_orthogonal hi.symm (e f i))).trans ?_
  exact (class201_activeSubspace_mem _ _).mp (e f j).property

private theorem class201_inner_active_projections (f g : CellL2) :
    HasSum (fun j => inner ℂ (activeProjection j f) (activeProjection j g)) (inner ℂ f g) := by
  let e := class201_activeHilbertSum.linearIsometryEquiv
  rw [← e.inner_map_map]
  apply (lp.hasSum_inner (𝕜 := ℂ) (e f) (e g)).congr_fun
  intro j
  rw [activeProjection_eq_repr,activeProjection_eq_repr]
  rfl

private theorem class201_normSq_active_projections (f : CellL2) :
    HasSum (fun j => ‖activeProjection j f‖^2) (‖f‖^2) := by
  simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using RCLike.hasSum_re ℂ
    (class201_inner_active_projections f f)

theorem class201_negativeResolvent_isSelfAdjoint (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β) :
    IsSelfAdjoint R.physical := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (R.physical f) g = inner ℂ f (R.physical g)
  apply (class201_inner_active_projections (R.physical f) g).unique
  apply (class201_inner_active_projections f (R.physical g)).congr_fun
  intro j
  rw [class201_projected_resolvent_inverse c a b β hc hβ R j f,
    class201_projected_resolvent_inverse c a b β hc hβ R j g]
  exact (potentialOperator_isSelfAdjoint (class201BlockInverse c a b β hc hβ j)
    (continuous_boundedPotential (class201BlockInverse c a b β hc hβ j).continuous)).isSymmetric _ _

private theorem class201_negativeResolvent_projection_commutes (c a b β : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (i : Class201ActiveLabel) (f : CellL2) :
    R.physical (activeProjection i f) = activeProjection i (R.physical f) := by
  apply activeProjection_ext
  intro j
  rw [class201_projected_resolvent_inverse c a b β hc hβ R j]
  by_cases hij : j = i
  · subst j
    rw [activeProjection_idempotent,activeProjection_idempotent,class201_projected_resolvent_inverse c a b β hc hβ R i]
  · rw [activeProjection_proj_zero hij,activeProjection_proj_zero hij,map_zero]

private def class201TestProfile (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (j : Class201ActiveLabel) : C(Cell,ℝ) :=
  ⟨fun x => 1-(μ+β)*class201BlockInverse c a b β hc hβ j x,
    continuous_const.sub (continuous_const.mul (class201BlockInverse c a b β hc hβ j).continuous)⟩

private theorem class201TestProfile_eq_div (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (j : Class201ActiveLabel) (x : Cell) :
    class201TestProfile c a b β μ hc hβ j x =
      (passivePanelFree a b j.1 j.2+class201PassivePotential c x-μ) /
        (passivePanelFree a b j.1 j.2+β+class201PassivePotential c x) := by
  change 1-(μ+β)*(passivePanelFree a b j.1 j.2+β+class201PassivePotential c x)⁻¹ = _
  have hd : passivePanelFree a b j.1 j.2+β+class201PassivePotential c x ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (passiveLevel_nonneg a b j) hβ)
      (passivePotential_nonneg c hc x)).ne'
  field_simp [hd]
  ring

private theorem class201TestProfile_depends (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (j : Class201ActiveLabel) :
    ∃ p : UnitAddCircle → ℝ, ∀ x, class201TestProfile c a b β μ hc hβ j x = p (x 2) := by
  obtain ⟨p,hp⟩ := passivePotential_depends c
  refine ⟨fun y => 1-(μ+β)*(passivePanelFree a b j.1 j.2+β+p y)⁻¹,fun x => ?_⟩
  change 1-(μ+β)*(passivePanelFree a b j.1 j.2+β+class201PassivePotential c x)⁻¹ = _
  rw [hp]

private theorem class201_test_projection (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (j : Class201ActiveLabel) (f : CellL2) :
    let T : CellL2 →L[ℂ] CellL2 := 1 - ((μ+β : ℝ) : ℂ) • R.physical
    let p := class201TestProfile c a b β μ hc hβ j
    activeProjection j (T f) = potentialOperator p (continuous_boundedPotential p.continuous)
      (activeProjection j f) := by
  let p := class201TestProfile c a b β μ hc hβ j
  let q := class201BlockInverse c a b β hc hβ j
  let u := activeProjection j f
  let v := potentialOperator q (continuous_boundedPotential q.continuous) u
  change activeProjection j ((1 - ((μ+β : ℝ) : ℂ) • R.physical) f) = _
  rw [sub_apply, one_apply_eq_self, smul_apply, map_sub,map_smul,
    class201_projected_resolvent_inverse c a b β hc hβ R j]
  change u - ((μ+β : ℝ) : ℂ) • v = potentialOperator p (continuous_boundedPotential p.continuous) u
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub u (((μ+β : ℝ) : ℂ) • v),Lp.coeFn_smul (((μ+β : ℝ) : ℂ)) v,
    potentialOperator_ae q _ u, potentialOperator_ae p _ u] with x hSub hSm hq hp
  rw [hSub,Pi.sub_apply,hSm,Pi.smul_apply,smul_eq_mul,hq,hp]
  change u x - ((μ+β : ℝ) : ℂ)*((q x : ℂ)*u x) = (↑(1-(μ+β)*q x) : ℂ)*u x
  push_cast
  ring

private theorem class201_test_preserves_sector (c a b β μ : ℝ) (hc : 0 < c) (hβ : 0 < β)
    (R : IncrementGraphResolventWithPotential class201ActiveTensor.field
      (class201LiteralPassivePotentialOperator c) (class201ActivePhase a b) β)
    (j : Class201ActiveLabel) {f : CellL2} (hf : activeProjection j f = f) :
    let T : CellL2 →L[ℂ] CellL2 := 1 - ((μ+β : ℝ) : ℂ) • R.physical
    let p := class201TestProfile c a b β μ hc hβ j
    T f = potentialOperator p (continuous_boundedPotential p.continuous) f := by
  have h := class201_test_projection c a b β μ hc hβ R j f
  let T : CellL2 →L[ℂ] CellL2 := 1 - ((μ+β : ℝ) : ℂ) • R.physical
  let p := class201TestProfile c a b β μ hc hβ j
  change activeProjection j (T f) = potentialOperator p (continuous_boundedPotential p.continuous) (activeProjection j f) at h
  rw [hf] at h
  refine Eq.trans ?_ h
  rw [sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,
    ← class201_negativeResolvent_projection_commutes c a b β hc hβ R, hf]

end PeriodicAcoustic
