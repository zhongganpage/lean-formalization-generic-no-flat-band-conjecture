import PeriodicAcoustic.Class39TransverseCover
import PeriodicAcoustic.Class39OpticalC1Input

/-! The physical axially varying Haar reference and bounds preserved by
transverse repetition. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class39

open Class37 Class43
attribute [local instance] circleHaarMeasureSpace
local instance repetitionProfileCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Take the transverse Haar average in the original physical coordinates. -/
def transverseHaarReference (α : Cell → ℝ) (t : ℝ) : ℝ :=
  ∫ y : TransverseCell, α (axialCirclePoint (t : UnitAddCircle) y)

theorem transverseHaarReference_periodic (α : Cell → ℝ) :
    Function.Periodic (transverseHaarReference α) 1 := by
  intro t
  have ht : (((t+1 : ℝ) : UnitAddCircle)) = (t : UnitAddCircle) := by
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  simp only [transverseHaarReference,ht]

theorem continuous_axialCirclePoint_right (s : UnitAddCircle) :
    Continuous (fun y : TransverseCell => axialCirclePoint s y) := by
  apply continuous_pi
  intro i
  exact Fin.cases continuous_const (fun j => continuous_apply j) i

theorem axialCirclePoint_hasDerivAt_repetition {α : Cell → ℝ}
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (t : ℝ) (y : TransverseCell) :
    HasDerivAt (fun s : ℝ => α (axialCirclePoint (s : UnitAddCircle) y))
      (realCoordinateDeriv 0 α (axialCirclePoint (t : UnitAddCircle) y)) t := by
  have htranslate (s r : ℝ) : axialCirclePoint ((s+r : ℝ) : UnitAddCircle) y =
      axialCirclePoint (s : UnitAddCircle) y + coordinateShift 0 r := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [axialCirclePoint,coordinateShift]
  have h := hα.hasDerivAt_translate (axialCirclePoint (t : UnitAddCircle) y) 0 0
  rw [coordinateShift_zero,add_zero,coordinateDeriv_ofReal α hα 0] at h
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have hs : HasDerivAt (fun s : ℝ => α (axialCirclePoint ((t+s : ℝ) : UnitAddCircle) y))
      (realCoordinateDeriv 0 α (axialCirclePoint (t : UnitAddCircle) y)) (t-t) := by
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re,sub_self,htranslate] using hh
  have ht (s : ℝ) : t + (s-t) = s := by ring
  simpa only [ht] using hs.comp_sub_const t t

theorem transverseHaarReference_hasDerivAt (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (t : ℝ) :
    HasDerivAt (transverseHaarReference α) (transverseHaarReference (realCoordinateDeriv 0 α) t) t := by
  let F (s : ℝ) (y : TransverseCell) := α (axialCirclePoint (s : UnitAddCircle) y)
  let D (s : ℝ) (y : TransverseCell) := realCoordinateDeriv 0 α (axialCirclePoint (s : UnitAddCircle) y)
  have hF (s : ℝ) : Continuous (F s) :=
    (Complex.continuous_re.comp hα.continuous).comp (continuous_axialCirclePoint_right _)
  have hDsm : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 α x : ℂ)) :=
    coordinateDeriv_ofReal α hα 0 ▸ hα.coordinateDerivative 0
  have hD (s : ℝ) : Continuous (D s) :=
    (Complex.continuous_re.comp hDsm.continuous).comp (continuous_axialCirclePoint_right _)
  obtain ⟨B,_,hBound⟩ := exists_axialDerivativesBounded_of_smooth hα 1
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := D)
    (s := univ) univ_mem (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hD t).aestronglyMeasurable (Eventually.of_forall fun y s _ => hBound 1 le_rfl (axialCirclePoint (s : UnitAddCircle) y))
    (integrable_const B) (Eventually.of_forall fun y s _ => axialCirclePoint_hasDerivAt_repetition hα s y)).2

theorem transverseHaarReference_smooth (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) : ContDiff ℝ ∞ (transverseHaarReference α) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing α with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (transverseHaarReference_hasDerivAt α hα t).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    have hDsm : SmoothPeriodicScalar (fun x => (realCoordinateDeriv 0 α x : ℂ)) :=
      coordinateDeriv_ofReal α hα 0 ▸ hα.coordinateDerivative 0
    have he : deriv (transverseHaarReference α) = transverseHaarReference (realCoordinateDeriv 0 α) :=
      funext fun t => (transverseHaarReference_hasDerivAt α hα t).deriv
    refine ⟨fun t => (transverseHaarReference_hasDerivAt α hα t).differentiableAt, by simp,?_⟩
    rw [he]
    exact ih _ hDsm

theorem transverseHaarReference_lower (α : Cell → ℝ) (hα : Continuous α) {a : ℝ}
    (ha : ∀ x, a ≤ α x) (t : ℝ) : a ≤ transverseHaarReference α t := by
  have hc : Continuous (fun y : TransverseCell => α (axialCirclePoint (t : UnitAddCircle) y)) :=
    hα.comp (continuous_axialCirclePoint_right _)
  have hi := integral_mono (μ := (volume : Measure TransverseCell)) (f := fun _ => a)
    (integrable_const a) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => ha (axialCirclePoint (t : UnitAddCircle) y))
  simpa only [integral_const,probReal_univ,one_smul,transverseHaarReference] using hi

theorem transverseCoverCell_axialCirclePoint (j : ℕ) (s : UnitAddCircle) (y : TransverseCell) :
    transverseCoverCell j (axialCirclePoint s y) = axialCirclePoint s (j • y) := by
  funext i
  fin_cases i <;> rfl

private theorem transverseCoverCell_translate (j : ℕ) (x : Cell) (t : ℝ) :
    transverseCoverCell j (x + coordinateShift 0 t) = transverseCoverCell j x + coordinateShift 0 t := by
  funext i
  fin_cases i <;> simp [transverseCoverCell,coordinateShift]

theorem realCoordinateDeriv_zero_comp_transverseCoverCell (j : ℕ) (α : Cell → ℝ) :
    realCoordinateDeriv 0 (α ∘ transverseCoverCell j) = (realCoordinateDeriv 0 α) ∘ transverseCoverCell j := by
  funext x
  simp only [realCoordinateDeriv,Function.comp_apply,transverseCoverCell_translate]

theorem axialDerivativesBounded_transverseCoverCell {N : ℕ} {B : ℝ} {α : Cell → ℝ}
    (hα : AxialDerivativesBounded N B α) (j : ℕ) : AxialDerivativesBounded N B (α ∘ transverseCoverCell j) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n] (α ∘ transverseCoverCell j) =
      ((realCoordinateDeriv 0)^[n] α) ∘ transverseCoverCell j := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,
        realCoordinateDeriv_zero_comp_transverseCoverCell]
  intro n hn x
  rw [he]
  exact hα n hn (transverseCoverCell j x)

theorem transverseCoverCell_smooth_profile (α : Cell → ℝ)
    (hα : SmoothPeriodicScalar (fun x => (α x : ℂ))) (j : ℕ) :
    SmoothPeriodicScalar (fun x => (α (transverseCoverCell j x) : ℂ)) := by
  let P (x : Phase) : Phase := ![x 0,(j : ℝ)*x 1,(j : ℝ)*x 2]
  have hP : ContDiff ℝ ∞ P := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_const.mul (contDiff_apply ℝ ℝ 1)
    · exact contDiff_const.mul (contDiff_apply ℝ ℝ 2)
  have he (x : Phase) : transverseCoverCell j (torusProjection x) = torusProjection (P x) := by
    funext i
    fin_cases i
    · rfl
    · change j • (x 1 : UnitAddCircle) = (↑((j : ℝ)*x 1) : UnitAddCircle)
      rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
    · change j • (x 2 : UnitAddCircle) = (↑((j : ℝ)*x 2) : UnitAddCircle)
      rw [← nsmul_eq_mul,AddCircle.coe_nsmul]
  change ContDiff ℝ ∞ (fun x : Phase => (α (transverseCoverCell j (torusProjection x)) : ℂ))
  simp_rw [he]
  exact hα.comp hP

end PeriodicAcoustic.Class39
