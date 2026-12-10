import PeriodicAcoustic.Class67GeometryPath
import PeriodicAcoustic.FiniteCoefficientArrays
import PeriodicAcoustic.FieldAERepresentative
import PeriodicAcoustic.AffineRellichInputs
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Operator-norm analyticity of the actual weak pencil along the
simultaneous geometry interpolation. -/

noncomputable section

open Set Filter MeasureTheory Polynomial UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class67

open Class43

attribute [local instance] circleHaarMeasureSpace

private def ContinuousCoefficients (p : Cell → ℝ[X]) : Prop :=
  ∀ n, Continuous (fun x => (p x).coeff n)

private theorem ContinuousCoefficients.const (r : ℝ[X]) :
    ContinuousCoefficients (fun _ : Cell => r) := fun _ => continuous_const

private theorem ContinuousCoefficients.C {f : Cell → ℝ} (h : Continuous f) :
    ContinuousCoefficients (fun x => C (f x)) := by
  intro n
  by_cases hn : n = 0
  · simpa only [hn, coeff_C_zero] using h
  · simpa only [coeff_C, hn, ite_false] using (continuous_const : Continuous (fun _ : Cell => (0 : ℝ)))

private theorem ContinuousCoefficients.add {p q : Cell → ℝ[X]}
    (hp : ContinuousCoefficients p) (hq : ContinuousCoefficients q) :
    ContinuousCoefficients (fun x => p x + q x) := by
  intro n
  simp only [coeff_add]
  exact continuous_add.comp ((hp n).prodMk (hq n))

private theorem ContinuousCoefficients.mul {p q : Cell → ℝ[X]}
    (hp : ContinuousCoefficients p) (hq : ContinuousCoefficients q) :
    ContinuousCoefficients (fun x => p x * q x) := by
  intro n
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun i _ => (hp i.1).mul (hq i.2)

private theorem ContinuousCoefficients.sum {ι : Type*} (s : Finset ι) {p : ι → Cell → ℝ[X]}
    (hp : ∀ i ∈ s, ContinuousCoefficients (p i)) :
    ContinuousCoefficients (fun x => ∑ i ∈ s, p i x) := by
  intro n
  simp only [finsetSum_coeff]
  exact continuous_finsetSum _ fun i hi => hp i hi n

/-- Four bounded coefficient fields describe the entire path on the
same physical form domain. -/
def geometryPathCoefficient (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ : ℝ) (l : Fin 4) : Field :=
  fun x i j => (geometryPathEntry α G c ψ γ x i j).coeff l.val

private theorem continuous_geometryPathEntry_coeffs (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (γ : ℝ) (i j : Fin 3) :
    ContinuousCoefficients (fun x => geometryPathEntry α G c ψ γ x i j) := by
  -- The explicit polynomial definition exposes all coefficient operations.
  have hD (l : Fin 2) : Continuous (fun x => c l + realCoordinateDeriv l.succ ψ x) := by
    apply continuous_const.add
    have hs : SmoothPeriodicScalar (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
    have hc := Complex.continuous_re.comp (hs.coordinateDerivative l.succ).continuous
    rw [coordinateDeriv_ofReal ψ hs l.succ] at hc
    exact hc
  have hT : Continuous transversePoint := continuous_pi fun l => continuous_apply l.succ
  unfold geometryPathEntry
  apply ContinuousCoefficients.add
  · apply ContinuousCoefficients.C
    by_cases hij : i = 0 ∧ j = 0
    · simpa [hij] using hα
    · simpa only [hij, ite_false] using (continuous_const : Continuous (fun _ : Cell => (0 : ℝ)))
  · apply ContinuousCoefficients.mul (ContinuousCoefficients.C
      (continuous_const.add (continuous_const.mul hα)))
    apply ContinuousCoefficients.sum
    intro l _
    apply ContinuousCoefficients.sum
    intro m _
    have hLift (n : Fin 2) (k : Fin 3) : ContinuousCoefficients (fun x =>
        Fin.cases (X * C (c n + realCoordinateDeriv n.succ ψ x))
          (fun r => C (if r = n then 1 else 0)) k) := by
      refine Fin.cases ?_ (fun r => ?_) k
      · exact ContinuousCoefficients.mul (ContinuousCoefficients.const X) (ContinuousCoefficients.C (hD n))
      · exact ContinuousCoefficients.const _
    apply ContinuousCoefficients.mul _ (hLift m j)
    apply ContinuousCoefficients.mul (hLift l i)
    exact ContinuousCoefficients.add (ContinuousCoefficients.const _)
      (ContinuousCoefficients.mul (ContinuousCoefficients.const X)
        (ContinuousCoefficients.C ((hG l m).comp hT)))

theorem geometryPathCoefficient_bounded (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (γ : ℝ) (l : Fin 4) :
    BoundedField (geometryPathCoefficient α G c ψ γ l) :=
  continuous_boundedField fun i j => continuous_geometryPathEntry_coeffs α hα G hG c ψ hψ γ i j l.val

theorem geometryPath_eq_coefficientField (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (γ s : ℝ) :
    geometryPath α G c ψ γ s =
      coefficientField 0 (geometryPathCoefficient α G c ψ γ) (fun l => s ^ (l.val : ℕ)) := by
  funext x i j
  rw [← eval_geometryPathEntry α G c ψ γ x i j s,
    eval_eq_sum_range' (lt_of_le_of_lt (natDegree_geometryPathEntry_le α G c ψ γ x i j)
      (by decide : 3 < 4)) s]
  simp only [coefficientField, coefficientDirection, Pi.zero_apply, zero_add, geometryPathCoefficient]
  rw [← Fin.sum_univ_eq_sum_range
    (fun n : ℕ => (geometryPathEntry α G c ψ γ x i j).coeff n * s ^ n) 4]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem geometryPath_bounded (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) (γ s : ℝ) :
    BoundedField (geometryPath α G c ψ γ s) := by
  rw [geometryPath_eq_coefficientField]
  exact coefficientField_bounded 0 _ (continuous_boundedField fun _ _ => continuous_const)
    (geometryPathCoefficient_bounded α hα G hG c ψ hψ γ) _

theorem analyticAt_geometryPathPencil (α : Cell → ℝ) (hα : Continuous α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ i j, Continuous (fun y => G y i j))
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (γ E : ℝ) (k : Phase) (s : ℝ) :
    AnalyticAt ℝ (fun t => formPencil (geometryPath α G c ψ γ t)
      (geometryPath_bounded α hα G hG c ψ hψ γ t) E k) s := by
  let B := geometryPathCoefficient α G c ψ γ
  let hB := geometryPathCoefficient_bounded α hα G hG c ψ hψ γ
  have hZ : BoundedField (0 : Field) := continuous_boundedField fun _ _ => continuous_const
  have he (i j : Fin 3) :
      (fun t => fieldEntryCLM (geometryPath α G c ψ γ t)
        (geometryPath_bounded α hα G hG c ψ hψ γ t) i j) =
      fun t : ℝ => fieldEntryCLM 0 hZ i j + ∑ l : Fin 4,
        ((t ^ l.val : ℝ) : ℂ) • fieldEntryCLM (B l) (hB l) i j := by
    funext t
    rw [fieldEntryCLM_congr_ae (geometryPath_bounded α hα G hG c ψ hψ γ t)
      (coefficientField_bounded 0 B hZ hB (fun l => t ^ l.val))
      (Filter.Eventually.of_forall (congrFun (geometryPath_eq_coefficientField α G c ψ γ t))) i j,
      fieldEntryCLM_coefficientField]
  unfold formPencil
  apply AnalyticAt.sub _ analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j _
  apply Schur.analyticAt_comp analyticAt_const
  apply Schur.analyticAt_comp _ analyticAt_const
  change AnalyticAt ℝ ((fun t => fieldEntryCLM (geometryPath α G c ψ γ t)
    (geometryPath_bounded α hα G hG c ψ hψ γ t) i j)) s
  rw [he]
  apply AnalyticAt.add analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro l _
  have hPow : AnalyticAt ℝ (fun t : ℝ => t ^ l.val) s :=
    (analyticAt_id : AnalyticAt ℝ (id : ℝ → ℝ) s).pow l.val
  exact ((Complex.ofRealCLM.analyticAt (s ^ l.val)).comp (f := fun t : ℝ => t ^ l.val) hPow).smul
    analyticAt_const

end PeriodicAcoustic.Class67
