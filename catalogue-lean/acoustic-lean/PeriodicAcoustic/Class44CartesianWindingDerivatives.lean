import PeriodicAcoustic.Class44CartesianWinding
import PeriodicAcoustic.Class41FastAxialBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivatives in the slow axial and last transverse directions leave
the fast winding fixed. The differentiated profiles still have zero
fast mean, and their weighted Fourier moments obey the same convergence. -/

noncomputable section

open Function Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff Topology

namespace PeriodicAcoustic.Class44

open Class41

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The derivative along a slow coordinate of the independent four-torus. -/
def slowFastDerivative (j : Fin 3) (f : UnitAddTorus (Fin 4) → ℝ)
    (x : UnitAddTorus (Fin 4)) : ℝ :=
  deriv (fun s : ℝ => f (x + Pi.single j.succ (s : UnitAddCircle))) 0

private theorem fastTorusProjection_slowTranslate (j : Fin 3) (y : Fin 4 → ℝ) (s : ℝ) :
    fastTorusProjection (y + s • Pi.single j.succ (1 : ℝ)) =
      fastTorusProjection y + Pi.single j.succ (s : UnitAddCircle) := by
  funext i
  change ((y i + s * (Pi.single j.succ 1 : Fin 4 → ℝ) i : ℝ) : UnitAddCircle) =
    (y i : UnitAddCircle) + _
  rw [AddCircle.coe_add]
  by_cases h : i = j.succ
  · subst i
    simp
  · simp [Pi.single_eq_of_ne h]

theorem slowFastDerivative_smooth (j : Fin 3) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) :
    ContDiff ℝ ∞ (slowFastDerivative j f ∘ fastTorusProjection) := by
  let e : Fin 4 → ℝ := Pi.single j.succ 1
  have he : slowFastDerivative j f ∘ fastTorusProjection =
      (fun y => fderiv ℝ (f ∘ fastTorusProjection) y e) := by
    funext y
    have hline : HasDerivAt (fun s : ℝ => y + s • e) e 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add y
    have h := (hf.differentiable (by simp) (y + (0:ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hline
    simpa only [e,slowFastDerivative,Function.comp_def,zero_smul,add_zero,
      fastTorusProjection_slowTranslate] using h.deriv
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem fastCirclePoint_slowTranslate (j : Fin 3) (x : Cell) (u : UnitAddCircle) (s : ℝ) :
    fastCirclePoint (x + coordinateShift j s) u =
      fastCirclePoint x u + Pi.single j.succ (s : UnitAddCircle) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [fastCirclePoint]
  · change (x + coordinateShift j s) k =
      x k + (Pi.single j.succ (s : UnitAddCircle) : UnitAddTorus (Fin 4)) k.succ
    by_cases hk : k = j
    · subst k
      simp [coordinateShift]
    · have hks : k.succ ≠ j.succ := fun h => hk (Fin.succ_inj.mp h)
      simp [coordinateShift,Pi.single_eq_of_ne hk,Pi.single_eq_of_ne hks]

private theorem realCoordinateDeriv_fastSlowSlice (j : Fin 3)
    (f : UnitAddTorus (Fin 4) → ℝ) (u : UnitAddCircle) :
    realCoordinateDeriv j (fun x => f (fastCirclePoint x u)) =
      fun x => slowFastDerivative j f (fastCirclePoint x u) := by
  funext x
  simp only [realCoordinateDeriv,slowFastDerivative,fastCirclePoint_slowTranslate]

private theorem realCoordinateDeriv_fastSlowWinding (j : Fin 3) (hj : j ≠ 1)
    (f : UnitAddTorus (Fin 4) → ℝ) (N : ℕ) :
    realCoordinateDeriv j (fun x : Cell => f (fastCirclePoint x (N • x 1))) =
      fun x : Cell => slowFastDerivative j f (fastCirclePoint x (N • x 1)) := by
  funext x
  have he (s : ℝ) : (x + coordinateShift j s) 1 = x 1 := by
    simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)]
  simp only [realCoordinateDeriv,slowFastDerivative,he,fastCirclePoint_slowTranslate]

private theorem continuous_fastCircle (x : Cell) : Continuous (fastCirclePoint x) := by
  apply continuous_pi
  exact Fin.cases continuous_id (fun _ => continuous_const)

/-- Taking a slow derivative preserves the zero mean in the independent
fast variable. Joint smoothness provides a common compact derivative bound. -/
theorem slowFastDerivative_fastMeanZero (j : Fin 3) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0) (x : Cell) :
    (∫ u : UnitAddCircle, slowFastDerivative j f (fastCirclePoint x u)) = 0 := by
  have hfC := fastTorusProjection_quotient.continuous_iff.mpr hf.continuous
  have hdC := fastTorusProjection_quotient.continuous_iff.mpr
    (slowFastDerivative_smooth j hf).continuous
  obtain ⟨B,hB,hBound⟩ := (isCompact_univ.image hdC).isBounded.exists_pos_norm_le
  let F (s : ℝ) (u : UnitAddCircle) := f (fastCirclePoint (x + coordinateShift j s) u)
  let D (s : ℝ) (u : UnitAddCircle) :=
    slowFastDerivative j f (fastCirclePoint (x + coordinateShift j s) u)
  have hF (s : ℝ) : Continuous (F s) := hfC.comp (continuous_fastCircle _)
  have hD (s : ℝ) : Continuous (D s) := hdC.comp (continuous_fastCircle _)
  have hFD (u : UnitAddCircle) (s : ℝ) : HasDerivAt (fun t => F t u) (D s u) s := by
    have hS := fastCircleSlice_smooth hf u
    have h := hS.hasDerivAt_translate x j s
    rw [coordinateDeriv_ofReal _ hS j,realCoordinateDeriv_fastSlowSlice] at h
    simpa only [F,D,Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure UnitAddCircle)) (F := F) (F' := D)
    (x₀ := (0:ℝ)) (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD 0).aestronglyMeasurable
    (Eventually.of_forall fun u s _ => hBound _ (mem_image_of_mem _ (mem_univ _)))
    (integrable_const B) (Eventually.of_forall fun u s _ => hFD u s)).2
  have hz : (fun s : ℝ => ∫ u : UnitAddCircle, F s u) = 0 := funext fun _ => hMean _
  rw [hz] at hd
  simpa only [D,coordinateShift_zero,add_zero] using
    hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))

/-- A Cartesian moment uses a fixed weight in the winding coordinate. -/
def cartesianWindingMoment (w : UnitAddCircle → ℂ) (f : UnitAddTorus (Fin 4) → ℝ)
    (N : ℕ) (x : Cell) : ℂ :=
  ∫ u : UnitAddCircle, w u*(f (fastCirclePoint ![x 0,u,x 2] (N • u)) : ℂ)

private theorem slowFreeze_translate (j : Fin 3) (hj : j ≠ 1)
    (x : Cell) (u : UnitAddCircle) (s : ℝ) :
    (![ (x + coordinateShift j s) 0, u, (x + coordinateShift j s) 2] : Cell) =
      (![x 0,u,x 2] : Cell) + coordinateShift j s := by
  funext i
  fin_cases i
  · rfl
  · change u = u + coordinateShift j s 1
    simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)]
  · rfl

private theorem continuous_cartesianSlice (x : Cell) :
    Continuous (fun u : UnitAddCircle => (![x 0,u,x 2] : Cell)) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

/-- Differentiating a weighted winding moment in a slow coordinate
commutes with the integral over the Cartesian winding circle. -/
theorem coordinateDeriv_cartesianWindingMoment (j : Fin 3) (hj : j ≠ 1)
    (w : UnitAddCircle → ℂ) (hw : Continuous w) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N : ℕ) :
    coordinateDeriv j (cartesianWindingMoment w f N) =
      cartesianWindingMoment w (slowFastDerivative j f) N := by
  funext x
  let Y (u : UnitAddCircle) : Cell := ![x 0,u,x 2]
  let fN (a : Cell) := f (fastCirclePoint a (N • a 1))
  let dN (a : Cell) := slowFastDerivative j f (fastCirclePoint a (N • a 1))
  let F (s : ℝ) (u : UnitAddCircle) := w u*(fN (Y u + coordinateShift j s) : ℂ)
  let D (s : ℝ) (u : UnitAddCircle) := w u*(dN (Y u + coordinateShift j s) : ℂ)
  have hfN := fastWinding_smooth hf N
  have hdN := fastWinding_smooth (slowFastDerivative_smooth j hf) N
  have hY (s : ℝ) : Continuous (fun u => Y u + coordinateShift j s) :=
    (continuous_cartesianSlice x).add continuous_const
  have hF (s : ℝ) : Continuous (F s) := hw.mul (hfN.continuous.comp (hY s))
  have hD (s : ℝ) : Continuous (D s) := hw.mul (hdN.continuous.comp (hY s))
  have hFD (u : UnitAddCircle) (s : ℝ) : HasDerivAt (fun t => F t u) (D s u) s := by
    have h := hfN.hasDerivAt_translate (Y u) j s
    rw [coordinateDeriv_ofReal _ hfN j,realCoordinateDeriv_fastSlowWinding j hj] at h
    exact h.const_mul (w u)
  obtain ⟨B,hB,hBound⟩ :=
    (isCompact_univ.image hdN.continuous).isBounded.exists_pos_norm_le
  obtain ⟨W,hW,hWeight⟩ := (isCompact_univ.image hw).isBounded.exists_pos_norm_le
  have hDB (u : UnitAddCircle) (s : ℝ) : ‖D s u‖ ≤ W*B := by
    rw [show D s u = w u*(dN (Y u + coordinateShift j s) : ℂ) from rfl,norm_mul]
    exact mul_le_mul (hWeight _ (mem_image_of_mem _ (mem_univ _)))
      (hBound _ (mem_image_of_mem _ (mem_univ _))) (norm_nonneg _) hW.le
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure UnitAddCircle)) (F := F) (F' := D)
    (x₀ := (0:ℝ)) (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD 0).aestronglyMeasurable (Eventually.of_forall fun u s _ => hDB u s)
    (integrable_const (W*B)) (Eventually.of_forall fun u s _ => hFD u s)).2
  have hWound (u : UnitAddCircle) (s : ℝ) :
      ((![x 0,u,x 2] : Cell) + coordinateShift j s) 1 = u := by
    change u + coordinateShift j s 1 = u
    simp [coordinateShift,Pi.single_eq_of_ne (Ne.symm hj)]
  have hEq (s : ℝ) : cartesianWindingMoment w f N (x + coordinateShift j s) = ∫ u, F s u := by
    simp only [cartesianWindingMoment,F,fN,Y,slowFreeze_translate j hj,hWound]
  unfold coordinateDeriv
  simp_rw [hEq]
  rw [hd.deriv]
  have hu (u : UnitAddCircle) : Y u 1 = u := rfl
  simp only [D,dN,coordinateShift_zero,add_zero,hu,Y,cartesianWindingMoment]

private theorem slowFastDerivative_iterate_smooth (j : Fin 3) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (n : ℕ) :
    ContDiff ℝ ∞ ((slowFastDerivative j)^[n] f ∘ fastTorusProjection) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact slowFastDerivative_smooth j ih

private theorem slowFastDerivative_iterate_mean (j : Fin 3) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0) (n : ℕ) :
    ∀ x : Cell, (∫ u : UnitAddCircle,
      ((slowFastDerivative j)^[n] f) (fastCirclePoint x u)) = 0 := by
  induction n with
  | zero => exact hMean
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact slowFastDerivative_fastMeanZero j (slowFastDerivative_iterate_smooth j hf n) ih

private theorem coordinateDeriv_iterate_cartesianWindingMoment (j : Fin 3) (hj : j ≠ 1)
    (w : UnitAddCircle → ℂ) (hw : Continuous w) {f : UnitAddTorus (Fin 4) → ℝ}
    (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection)) (N n : ℕ) :
    (coordinateDeriv j)^[n] (cartesianWindingMoment w f N) =
      cartesianWindingMoment w ((slowFastDerivative j)^[n] f) N := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact coordinateDeriv_cartesianWindingMoment j hj w hw
      (slowFastDerivative_iterate_smooth j hf n) N

/-- Every finite range of slow axial and last-transverse derivatives
of fixed weighted moments converges uniformly. The weight depends only
on the wound variable, as for a fixed pulled-back optical character. -/
theorem eventually_uniform_cartesianWindingMoment_derivatives_lt
    (w : UnitAddCircle → ℂ) (hw : Continuous w)
    {f : UnitAddTorus (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, f (fastCirclePoint x u)) = 0)
    (k l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (m : Fin (k+1)) (n : Fin (l+1)) (x : Cell),
      ‖((coordinateDeriv 0)^[m.val] ((coordinateDeriv 2)^[n.val]
        (cartesianWindingMoment w f N))) x‖ < ε := by
  apply eventually_all.mpr
  intro m
  apply eventually_all.mpr
  intro n
  let g := (slowFastDerivative 2)^[n.val] f
  let h := (slowFastDerivative 0)^[m.val] g
  have hg := slowFastDerivative_iterate_smooth 2 hf n.val
  have hgMean := slowFastDerivative_iterate_mean 2 hf hMean n.val
  have hh := slowFastDerivative_iterate_smooth 0 hg m.val
  have hhMean := slowFastDerivative_iterate_mean 0 hg hgMean m.val
  have hhC : Continuous h := fastTorusProjection_quotient.continuous_iff.mpr hh.continuous
  filter_upwards [eventually_uniform_weighted_cartesian_windingIntegral_lt h hhC hhMean
      (fun x : Cell => w (x 1)) (hw.comp (continuous_apply 1)) hε] with N hN
  intro x
  rw [coordinateDeriv_iterate_cartesianWindingMoment 2 (by decide) w hw hf N n.val,
    coordinateDeriv_iterate_cartesianWindingMoment 0 (by decide) w hw hg N m.val]
  exact hN (x 0) (x 2)


private theorem realCoordinateDeriv_iterate_fastSlowWinding (j : Fin 3) (hj : j ≠ 1)
    (f : UnitAddTorus (Fin 4) → ℝ) (N k : ℕ) :
    (realCoordinateDeriv j)^[k] (fun x : Cell => f (fastCirclePoint x (N • x 1))) =
      fun x : Cell => ((slowFastDerivative j)^[k] f) (fastCirclePoint x (N • x 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,realCoordinateDeriv_fastSlowWinding j hj]
    simp only [Function.iterate_succ_apply']

/-- Cartesian winding of a jointly smooth profile has uniform slow
axial and vertical derivative bounds of every fixed finite order. -/
theorem exists_uniform_cartesianWinding_slowDerivativeBound
    {f : UnitAddTorus (Fin 4) → ℝ} (hf : ContDiff ℝ ∞ (f ∘ fastTorusProjection))
    (k l : ℕ) :
    ∃ B ≥ 0, ∀ (m : Fin (k+1)) (n : Fin (l+1)) (N : ℕ) (x : Cell),
      |((realCoordinateDeriv 0)^[m.val] ((realCoordinateDeriv 2)^[n.val]
        (fun y : Cell => f (fastCirclePoint y (N • y 1))))) x| ≤ B := by
  have hbounded (m : Fin (k+1)) (n : Fin (l+1)) :
      ∃ B ≥ 0, ∀ y, |((slowFastDerivative 0)^[m.val] ((slowFastDerivative 2)^[n.val] f)) y| ≤ B := by
    let F := (slowFastDerivative 0)^[m.val] ((slowFastDerivative 2)^[n.val] f)
    have hF : Continuous F := fastTorusProjection_quotient.continuous_iff.mpr
      (slowFastDerivative_iterate_smooth 0 (slowFastDerivative_iterate_smooth 2 hf n.val) m.val).continuous
    obtain ⟨B,hB,hCap⟩ := (isCompact_univ.image hF).isBounded.exists_pos_norm_le
    exact ⟨B,hB.le,fun y => by simpa only [Real.norm_eq_abs] using hCap _ (mem_image_of_mem _ (mem_univ y))⟩
  choose B hB hCap using hbounded
  refine ⟨∑ m, ∑ n, B m n, Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun n _ => hB m n)),?_⟩
  intro m n N x
  rw [realCoordinateDeriv_iterate_fastSlowWinding 2 (by decide) f N n.val,
    realCoordinateDeriv_iterate_fastSlowWinding 0 (by decide) ((slowFastDerivative 2)^[n.val] f)
      N m.val]
  exact (hCap m n _).trans
    ((Finset.single_le_sum (fun j _ => hB m j) (Finset.mem_univ n)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hB i j))
        (Finset.mem_univ m)))
end PeriodicAcoustic.Class44
