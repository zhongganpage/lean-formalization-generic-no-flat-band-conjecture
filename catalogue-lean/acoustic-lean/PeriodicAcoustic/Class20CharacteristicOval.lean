import PeriodicAcoustic.Class20AveragedCurvature
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! The averaged characteristic norm parametrizes an actual compact
oval by one positive radius in every nonzero direction. -/

noncomputable section

open Set Metric MeasureTheory
open scoped Interval

namespace PeriodicAcoustic.Class20

private def binaryPolar (a b c : ℝ) (x y : ℝ × ℝ) : ℝ :=
  a*x.1*y.1+b*(x.1*y.2+x.2*y.1)+c*x.2*y.2

private theorem transverseNorm_triangle (a b c : ℝ) (x y : ℝ × ℝ)
    (hx : 0 ≤ transverseQuadratic a b c x) (hy : 0 ≤ transverseQuadratic a b c y)
    (hDet : 0 ≤ a*c-b^2) :
    Real.sqrt (transverseQuadratic a b c (x+y)) ≤
      Real.sqrt (transverseQuadratic a b c x)+Real.sqrt (transverseQuadratic a b c y) := by
  let Q := transverseQuadratic a b c
  let P := binaryPolar a b c x y
  have hA : Q (x+y) = Q x+2*P+Q y := by
    simp only [Q,P,binaryPolar,transverseQuadratic,Prod.fst_add,Prod.snd_add]
    ring
  have hC : Q x*Q y-P^2 = (a*c-b^2)*(x.1*y.2-x.2*y.1)^2 := by
    simp only [Q,P,binaryPolar,transverseQuadratic]
    ring
  have hPSq : P^2 ≤ Q x*Q y := by
    rw [← sub_nonneg,hC]
    exact mul_nonneg hDet (sq_nonneg _)
  have hSqrtSq : (Real.sqrt (Q x)*Real.sqrt (Q y))^2 = Q x*Q y := by
    rw [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hy]
  have hPP : P ≤ Real.sqrt (Q x)*Real.sqrt (Q y) := by
    have hPos : 0 ≤ Real.sqrt (Q x)*Real.sqrt (Q y) := by positivity
    have hSq : |P|^2 ≤ (Real.sqrt (Q x)*Real.sqrt (Q y))^2 := by
      rw [sq_abs,hSqrtSq]
      exact hPSq
    exact (le_abs_self P).trans ((sq_le_sq₀ (abs_nonneg _) hPos).mp hSq)
  have h : Q (x+y) ≤ (Real.sqrt (Q x)+Real.sqrt (Q y))^2 := by
    rw [hA]
    nlinarith only [hPP,Real.sq_sqrt hx,Real.sq_sqrt hy]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

private theorem transverseNorm_neg (a b c : ℝ) (x : ℝ × ℝ) :
    Real.sqrt (transverseQuadratic a b c (-x)) = Real.sqrt (transverseQuadratic a b c x) := by
  congr 1
  simp only [transverseQuadratic,Prod.fst_neg,Prod.snd_neg]
  ring

/-- The upper ellipticity constant gives a global Lipschitz bound for
the average of the optical norms. -/
theorem averagedTransverseNorm_sub_le (a b c : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {B : ℝ} (hB : 0 ≤ B)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t*c t-(b t)^2)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      0 ≤ transverseQuadratic (a t) (b t) (c t) z ∧
      transverseQuadratic (a t) (b t) (c t) z ≤ B*‖z‖^2)
    (x y : ℝ × ℝ) :
    ‖averagedTransverseNorm a b c x-averagedTransverseNorm a b c y‖ ≤ Real.sqrt B*‖x-y‖ := by
  let F (z : ℝ × ℝ) (t : ℝ) := Real.sqrt (transverseQuadratic (a t) (b t) (c t) z)
  have hF (z : ℝ × ℝ) : Continuous (F z) := by simp only [F,transverseQuadratic]; fun_prop
  change ‖(∫ t in (0 : ℝ)..1, F x t)-(∫ t in (0 : ℝ)..1, F y t)‖ ≤ _
  rw [← intervalIntegral.integral_sub ((hF x).intervalIntegrable 0 1) ((hF y).intervalIntegrable 0 1)]
  have hPos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F x t-F y t‖ ≤ Real.sqrt B*‖x-y‖ := by
    have hTriangle (z z' : ℝ × ℝ) : F (z+z') t ≤ F z t+F z' t :=
      transverseNorm_triangle (a t) (b t) (c t) z z' (hQ t ht z).1 (hQ t ht z').1 (hDet t ht)
    have h1 := hTriangle (x-y) y
    have h2 := hTriangle (y-x) x
    rw [sub_add_cancel] at h1 h2
    have hNeg : F (y-x) t = F (x-y) t := by
      rw [← neg_sub]
      exact transverseNorm_neg _ _ _ _
    rw [hNeg] at h2
    have hRoot : F (x-y) t ≤ Real.sqrt B*‖x-y‖ := by
      have he := Real.sqrt_le_sqrt (hQ t ht (x-y)).2
      rw [Real.sqrt_mul hB,Real.sqrt_sq (norm_nonneg _)] at he
      exact he
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,by linarith⟩
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => F x t-F y t)
    (fun t ht => by
      have ht' := uIoc_subset_uIcc ht
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht'
      exact hPos t ht')
  simpa only [sub_zero,abs_one,mul_one] using he

/-- Positive homogeneity of the actual averaged characteristic norm. -/
theorem averagedTransverseNorm_smul_nonneg (a b c : ℝ → ℝ) (x : ℝ × ℝ) {l : ℝ} (hl : 0 ≤ l) :
    averagedTransverseNorm a b c (l • x) = l*averagedTransverseNorm a b c x := by
  unfold averagedTransverseNorm
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.sqrt (transverseQuadratic (a t) (b t) (c t) (l • x)) =
    l*Real.sqrt (transverseQuadratic (a t) (b t) (c t) x)
  have he : transverseQuadratic (a t) (b t) (c t) (l • x) =
      l^2*transverseQuadratic (a t) (b t) (c t) x := by
    change a t*(l*x.1)^2+2*b t*(l*x.1)*(l*x.2)+c t*(l*x.2)^2 = _
    unfold transverseQuadratic
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl]

/-- Each nonzero ray with positive averaged optical norm meets the
characteristic oval at one radius, explicitly the reciprocal norm. -/
theorem existsUnique_characteristicOval_radius (a b c : ℝ → ℝ) (x : ℝ × ℝ)
    (hJ : 0 < averagedTransverseNorm a b c x) :
    ∃! l : ℝ, 0 < l ∧ averagedTransverseNorm a b c (l • x) = 1 := by
  have hInv : 0 < (averagedTransverseNorm a b c x)⁻¹ := inv_pos.mpr hJ
  refine ⟨(averagedTransverseNorm a b c x)⁻¹, ⟨hInv,?_⟩,?_⟩
  · rw [averagedTransverseNorm_smul_nonneg a b c x hInv.le,inv_mul_cancel₀ hJ.ne']
  · intro l hl
    have he := hl.2
    rw [averagedTransverseNorm_smul_nonneg a b c x hl.1.le] at he
    rw [← one_div]
    exact (eq_div_iff hJ.ne').mpr he

/-- The averaged norm inherits both real ellipticity bounds. -/
theorem averagedTransverseNorm_bounds (a b c : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      A*‖z‖^2 ≤ transverseQuadratic (a t) (b t) (c t) z ∧
      transverseQuadratic (a t) (b t) (c t) z ≤ B*‖z‖^2)
    (x : ℝ × ℝ) :
    Real.sqrt A*‖x‖ ≤ averagedTransverseNorm a b c x ∧
      averagedTransverseNorm a b c x ≤ Real.sqrt B*‖x‖ := by
  let f (t : ℝ) := Real.sqrt (transverseQuadratic (a t) (b t) (c t) x)
  have hf : Continuous f := by unfold f transverseQuadratic; fun_prop
  have hfL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Real.sqrt A*‖x‖ ≤ f t := by
    have he := Real.sqrt_le_sqrt (hQ t ht x).1
    rwa [Real.sqrt_mul hA,Real.sqrt_sq (norm_nonneg _)] at he
  have hfU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f t ≤ Real.sqrt B*‖x‖ := by
    have he := Real.sqrt_le_sqrt (hQ t ht x).2
    rwa [Real.sqrt_mul hB,Real.sqrt_sq (norm_nonneg _)] at he
  have hL := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    intervalIntegrable_const (hf.intervalIntegrable 0 1) hfL
  have hU := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
    (hf.intervalIntegrable 0 1) intervalIntegrable_const hfU
  simpa only [averagedTransverseNorm,f,intervalIntegral.integral_const,sub_zero,one_smul] using And.intro hL hU

/-- Uniform real ellipticity places the actual characteristic oval
inside a compact, nonzero annulus. -/
theorem isCompact_characteristicOval (a b c : ℝ → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hDet : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t*c t-(b t)^2)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ × ℝ,
      A*‖z‖^2 ≤ transverseQuadratic (a t) (b t) (c t) z ∧
      transverseQuadratic (a t) (b t) (c t) z ≤ B*‖z‖^2) :
    IsCompact {x | averagedTransverseNorm a b c x = 1} ∧
    ∀ x, averagedTransverseNorm a b c x = 1 →
      1/Real.sqrt B ≤ ‖x‖ ∧ ‖x‖ ≤ 1/Real.sqrt A := by
  have hLip : LipschitzWith ⟨Real.sqrt B,Real.sqrt_nonneg _⟩ (averagedTransverseNorm a b c) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      simp only [dist_eq_norm]
      change ‖averagedTransverseNorm a b c x-averagedTransverseNorm a b c y‖ ≤ Real.sqrt B*‖x-y‖
      exact averagedTransverseNorm_sub_le a b c ha hb hc hB.le hDet
          (fun t ht z => ⟨(mul_nonneg hA.le (sq_nonneg _)).trans (hQ t ht z).1,(hQ t ht z).2⟩) x y)
  have hClosed : IsClosed {x | averagedTransverseNorm a b c x = 1} :=
    isClosed_eq hLip.continuous continuous_const
  have hAnn (x : ℝ × ℝ) (hx : averagedTransverseNorm a b c x = 1) :
      1/Real.sqrt B ≤ ‖x‖ ∧ ‖x‖ ≤ 1/Real.sqrt A := by
    have hBounds := averagedTransverseNorm_bounds a b c ha hb hc hA.le hB.le hQ x
    rw [hx] at hBounds
    refine ⟨(div_le_iff₀ (Real.sqrt_pos.2 hB)).mpr ?_,
      (le_div_iff₀ (Real.sqrt_pos.2 hA)).mpr ?_⟩ <;> linarith [hBounds.1,hBounds.2]
  refine ⟨(isCompact_closedBall (0 : ℝ × ℝ) (1/Real.sqrt A)).of_isClosed_subset hClosed
    (fun x hx => ?_),hAnn⟩
  rw [mem_closedBall,dist_zero_right]
  exact (hAnn x hx).2


end PeriodicAcoustic.Class20
