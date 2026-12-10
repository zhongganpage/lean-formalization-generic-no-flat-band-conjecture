import PeriodicAcoustic.Class41ShiftedCircleTrialCount
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Strict circle trial counts are Borel in the channel momentum and
the last phase. The finite trial space persists by compactness of its
unit sphere after translating the shifted momentum graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus Set Module
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace

private def circlePhaseMove (β γ : ℝ) : ShiftedCircleGraph β →ₗ[ℂ] ShiftedCircleGraph γ where
  toFun u := ⟨(u.val.1,u.val.2+((γ-β : ℝ) : ℂ) • u.val.1), by
    apply (mem_shiftedCircleGraph_iff _ _).mpr
    intro n
    simp only [← fourierBasis_repr, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [u.property n]
    push_cast
    ring⟩
  map_add' u v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change u.val.2+v.val.2+((γ-β : ℝ) : ℂ) • (u.val.1+v.val.1) = _
      rw [smul_add]
      change _ = (u.val.2+((γ-β : ℝ) : ℂ) • u.val.1)+(v.val.2+((γ-β : ℝ) : ℂ) • v.val.1)
      abel
  map_smul' d u := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change d • u.val.2+((γ-β : ℝ) : ℂ) • (d • u.val.1) =
        d • (u.val.2+((γ-β : ℝ) : ℂ) • u.val.1)
      rw [smul_add, smul_comm ((γ-β : ℝ) : ℂ) d]

private theorem circlePhaseMove_injective (β γ : ℝ) :
    Function.Injective (circlePhaseMove β γ) := by
  intro u v h
  exact shiftedCircleValue_injective β (congrArg (fun x : ShiftedCircleGraph γ => x.val.1) h)

private theorem circlePhaseMove_self {β : ℝ} (u : ShiftedCircleGraph β) :
    circlePhaseMove β β u = u := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change u.val.2 + ((β-β : ℝ) : ℂ) • u.val.1 = u.val.2
    simp

private theorem shiftedCircleQuadratic_real_smul {β : ℝ} (κ t : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) (r : ℝ)
    (u : ShiftedCircleGraph β) :
    shiftedCircleQuadratic κ t V B hV hB ((r:ℂ) • u) =
      r^2 * shiftedCircleQuadratic κ t V B hV hB u := by
  simp only [shiftedCircleQuadratic, shiftedCircleWeakForm, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]
  ring

/-- The superlevel sets of the strict trial count in two physical phase
parameters are open. -/
theorem isOpen_shiftedCircle_strictTrialCount_ge {κ : ℝ} (hκ : 0 < κ) (E : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) (k : ℕ) :
    IsOpen {p : ℝ × ℝ | k ≤ strictTrialCount
      (shiftedCircleQuadratic (β := p.2) κ (p.1^2) V B hV hB) shiftedCircleMass E} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,hU,hTrial,hRank⟩ := trialCount_attained _
    (bddAbove_shiftedCircle_strictTrialDimensions (β := p.2) hκ (p.1^2) E V B hV hB)
  let _ : FiniteDimensional ℂ U := hU
  let _ : ProperSpace U := FiniteDimensional.proper ℂ U
  let A (x : ℝ × ℝ) (u : U) := circlePhaseMove p.2 x.2 (u : ShiftedCircleGraph p.2)
  let R (x : ℝ × ℝ) (u : U) :=
    shiftedCircleQuadratic κ (x.1^2) V B hV hB (A x u) - E*shiftedCircleMass (A x u)
  have hCont : Continuous (fun y : (ℝ × ℝ) × U => R y.1 y.2) := by
    let f (u : U) := u.val.val.1
    let g (u : U) := u.val.val.2
    have hf : Continuous f := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have he (y : (ℝ × ℝ) × U) : R y.1 y.2 =
        κ * ‖g y.2 + ((y.1.2-p.2 : ℝ) : ℂ) • f y.2‖^2 +
        (inner ℂ (f y.2) (layeredCirclePotential V hV (f y.2))).re +
        y.1.1^2 * (inner ℂ (f y.2) (layeredCirclePotential B hB (f y.2))).re - E*‖f y.2‖^2 := by
      simp only [R, shiftedCircleQuadratic, shiftedCircleWeakForm, shiftedCircleMass,
        Complex.add_re, Complex.re_ofReal_mul]
      congr 1
      rw [show (inner ℂ (shiftedCircleMomentum y.1.2 (A y.1 y.2))
        (shiftedCircleMomentum y.1.2 (A y.1 y.2))).re =
        ‖shiftedCircleMomentum y.1.2 (A y.1 y.2)‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
      rfl
    simp_rw [he]
    fun_prop
  let Z := Metric.sphere (0 : U) 1
  have hZ : IsCompact Z := isCompact_sphere _ _
  have hTube : ({p} : Set (ℝ × ℝ)) ×ˢ Z ⊆ {y : (ℝ × ℝ) × U | R y.1 y.2 < 0} := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    rw [mem_singleton_iff] at hx
    change x = p at hx
    subst x
    have hnu : u ≠ 0 := by
      intro hn
      simp [Z,hn] at hu
    change R p u < 0
    apply sub_neg.mpr
    have h := hTrial u u.property (fun hn => hnu (Subtype.ext hn))
    simpa only [A, circlePhaseMove_self] using h
  obtain ⟨O, W, hO, _, hpO, hZW, hOW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := p)) hZ (isOpen_lt hCont continuous_const) hTube
  apply Filter.mem_of_superset (hO.mem_nhds (hpO rfl))
  intro x hx
  let f : U →ₗ[ℂ] ShiftedCircleGraph x.2 := (circlePhaseMove p.2 x.2).comp U.subtype
  have hfinj : Function.Injective f := (circlePhaseMove_injective p.2 x.2).comp Subtype.val_injective
  have hRange (w : ShiftedCircleGraph x.2) (hw : w ∈ f.range) (hn : w ≠ 0) :
      shiftedCircleQuadratic κ (x.1^2) V B hV hB w < E*shiftedCircleMass w := by
    obtain ⟨u,rfl⟩ := hw
    have hu : u ≠ 0 := fun h => hn (by rw [h,map_zero])
    have hnorm : 0 < ‖u‖ := by
      change 0 < ‖u.val.val‖
      exact norm_pos_iff.mpr fun h => hu (Subtype.ext (Subtype.ext h))
    let r : ℝ := ‖u‖⁻¹
    let v : U := (r:ℂ) • u
    have hvZ : v ∈ Z := by
      rw [Metric.mem_sphere]
      change dist ((r:ℂ) • u.val.val) (0 : LayeredCircleL2 × LayeredCircleL2) = 1
      rw [dist_zero_right,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
      exact inv_mul_cancel₀ hnorm.ne'
    have h := hOW (show (x,v) ∈ O ×ˢ W from ⟨hx,hZW hvZ⟩)
    change shiftedCircleQuadratic κ (x.1^2) V B hV hB (f v) -
      E*shiftedCircleMass (f v) < 0 at h
    rw [show v = (r:ℂ) • u from rfl, map_smul, shiftedCircleQuadratic_real_smul] at h
    have hM : shiftedCircleMass ((r:ℂ) • f u) = r^2*shiftedCircleMass (f u) := by
      simp only [shiftedCircleMass,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [hM, mul_left_comm E, ← mul_sub] at h
    by_contra! hn'
    exact h.not_ge (mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hn'))
  have hCnt := finrank_le_trialCount _
    (bddAbove_shiftedCircle_strictTrialDimensions (β := x.2) hκ (x.1^2) E V B hV hB) f.range hRange
  rw [← (LinearEquiv.ofInjective f hfinj).finrank_eq, hRank] at hCnt
  exact (show k ≤ strictTrialCount
    (shiftedCircleQuadratic (β := p.2) κ (p.1^2) V B hV hB) shiftedCircleMass E from hp).trans hCnt

/-- Two strict cutoffs give a jointly measurable count gap without
requiring a measurable eigenbasis or an ordered list of eigenvalues. -/
theorem measurableSet_shiftedCircle_strictCountGap {κ : ℝ} (hκ : 0 < κ) (lo hi : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    let Q (x : ℝ × ℝ) := shiftedCircleQuadratic (β := x.2) κ (x.1^2) V B hV hB
    MeasurableSet {x : ℝ × ℝ | strictTrialCount (Q x) shiftedCircleMass lo <
      strictTrialCount (Q x) shiftedCircleMass hi} := by
  dsimp only
  let Q (x : ℝ × ℝ) := shiftedCircleQuadratic (β := x.2) κ (x.1^2) V B hV hB
  let L (x : ℝ × ℝ) := strictTrialCount (Q x) shiftedCircleMass lo
  let H (x : ℝ × ℝ) := strictTrialCount (Q x) shiftedCircleMass hi
  change MeasurableSet {x | L x < H x}
  have he : {x | L x < H x} = ⋃ j : ℕ, {x | j ≤ H x} \ {x | j ≤ L x} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨L x+1, (Nat.succ_le_iff.mpr hx), Nat.not_succ_le_self _⟩
    · intro hx
      obtain ⟨j,hj,hn⟩ := mem_iUnion.mp hx
      change j ≤ H x at hj
      change ¬ j ≤ L x at hn
      exact (lt_of_not_ge hn).trans_le hj
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    (isOpen_shiftedCircle_strictTrialCount_ge hκ hi V B hV hB j).measurableSet.diff
      (isOpen_shiftedCircle_strictTrialCount_ge hκ lo V B hV hB j).measurableSet

end PeriodicAcoustic.Class41