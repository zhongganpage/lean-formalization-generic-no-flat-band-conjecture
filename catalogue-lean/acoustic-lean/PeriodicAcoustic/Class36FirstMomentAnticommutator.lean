import PeriodicAcoustic.Class37SmoothSameSignWeighted
import PeriodicAcoustic.Class37SmoothOuterCrossLimit

/-! Absolute physical anticommutator bounds using one Fourier moment.
The normalization uses half a power of the nonzero axial momentum. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The normalized anticommutator coefficient grows at most linearly
with the axial lag when both momenta have nonzero labels. -/
theorem axialNormalizedSameSignWeight_firstMoment_le {r m : ℤ} (hr : r ≠ 0) (hm : m ≠ 0) :
    axialNormalizedSameSignWeight r m ≤ 2+|(r : ℝ)-(m : ℝ)| := by
  let x := |(r : ℝ)|
  let y := |(m : ℝ)|
  let z := Real.sqrt x*Real.sqrt y
  have hx : 1 ≤ x := by dsimp only [x]; exact_mod_cast Int.one_le_abs hr
  have hy : 1 ≤ y := by dsimp only [y]; exact_mod_cast Int.one_le_abs hm
  have hmin : min x y ≤ z := by
    have hh := mul_le_mul (Real.sqrt_le_sqrt (min_le_left x y))
      (Real.sqrt_le_sqrt (min_le_right x y)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (le_min ((by norm_num : (0 : ℝ) ≤ 1).trans hx) ((by norm_num : (0 : ℝ) ≤ 1).trans hy))] at hh
  have hz₁ : 1 ≤ z := (le_min hx hy).trans hmin
  have hz : 0 < z := zero_lt_one.trans_le hz₁
  have he : x+y = 2*min x y+|x-y| := by
    rcases le_total x y with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hb : |x-y| ≤ |(r : ℝ)-(m : ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
  have hpi : 0 < 2*Real.pi := by positivity
  rw [axialNormalizedSameSignWeight,axialGeometricWeight_eq,axialLabelMomentum,axialLabelMomentum,
    abs_mul,abs_mul (2*Real.pi),abs_of_pos hpi,← mul_add,mul_div_mul_left _ _ hpi.ne']
  change (x+y)/z ≤ 2+|(r : ℝ)-(m : ℝ)|
  apply (div_le_iff₀ hz).mpr
  rw [he,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hmin (by positivity))
    (hb.trans (le_mul_of_one_le_right (abs_nonneg _) hz₁))

/-- The first-moment allowance for the normalized one-sign perturbation. -/
def axialAnticommutatorFirstMoment (e : ℤ → ℝ) : ℝ := ∑' j : ℤ, (2+|(j : ℝ)|)*e j

private theorem summable_anticoeff (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (h : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j)) :
    Summable (fun j : ℤ => (2+|(j : ℝ)|)*e j) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (he j)) _ (h.mul_left 2)
  intro j
  have hj : 2+|(j : ℝ)| ≤ 2*(1+|(j : ℝ)|) := by linarith only [abs_nonneg (j : ℝ)]
  exact (mul_le_mul_of_nonneg_right hj (he j)).trans_eq (by ring)

private theorem finite_axial_anticommutator_abs_le_first_moment
    (T : CellL2 →L[ℂ] CellL2) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (h : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j))
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    (J : Finset ℤ) (hJ : ∀ r ∈ J, r ≠ 0) {u : formGraph 0}
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    |axialAnticommutatorValue T u| ≤ axialAnticommutatorFirstMoment e*finiteAxialWeightedMass J (formGraphValue 0 u) := by
  let f := formGraphValue 0 u
  let X (r : ℤ) := axialL2Projection r f
  let w (r : ℤ) := (Real.sqrt |axialLabelMomentum r| : ℂ) • X r
  let μ := finiteAxialWeightedMass J f
  let q (j : ℤ) := (2+|(j : ℝ)|)*e j
  let C (r m : ℤ) := (inner ℂ (w r) (T (w m))).re
  let A (r m : ℤ) := (inner ℂ (X r) (T (X m))).re
  have hf : f = ∑ r ∈ J, X r := (sum_axialL2Projection_of_support J hu).symm
  have hg : formGraphGrad 0 0 u = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • X r := axialGraphGrad_eq_weighted_projection_sum J hu
  have hAnti : axialAnticommutatorValue T u = ∑ r ∈ J, ∑ m ∈ J,
      (axialLabelMomentum r+axialLabelMomentum m)*A r m := by
    change ((inner ℂ (formGraphGrad 0 0 u) (T f)).re+(inner ℂ f (T (formGraphGrad 0 0 u))).re) = _
    rw [hg,hf]
    simp only [map_sum,map_smul]
    simp only [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [A]
    ring
  have hGeom (r m : ℤ) : axialGeometricWeight r m = Real.sqrt |axialLabelMomentum r| * Real.sqrt |axialLabelMomentum m| := by
    rw [axialGeometricWeight,abs_mul,Real.sqrt_mul (abs_nonneg _)]
  have hC (r m : ℤ) : C r m = axialGeometricWeight r m*A r m := by
    rw [hGeom]
    simp only [C,A,w,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hrow (r m : ℤ) (hr : r ∈ J) (hm : m ∈ J) :
      |(axialLabelMomentum r+axialLabelMomentum m)*A r m| ≤ q (r-m)*‖w r‖*‖w m‖ := by
    have hP {s : ℤ} (hs : s ≠ 0) : 0 < |axialLabelMomentum s| := by
      apply abs_pos.mpr
      unfold axialLabelMomentum
      exact mul_ne_zero (by positivity) (by exact_mod_cast hs)
    have hden : 0 < axialGeometricWeight r m := by
      rw [hGeom]
      exact mul_pos (Real.sqrt_pos.mpr (hP (hJ r hr))) (Real.sqrt_pos.mpr (hP (hJ m hm)))
    have hwt := axialNormalizedSameSignWeight_firstMoment_le (hJ r hr) (hJ m hm)
    have hInner : |C r m| ≤ e (r-m)*‖w r‖*‖w m‖ :=
      (Complex.abs_re_le_norm _).trans (hT r m (smul_axialL2Projection_support f r _)
        (smul_axialL2Projection_support f m _))
    rw [abs_mul]
    calc
      _ ≤ (|axialLabelMomentum r|+|axialLabelMomentum m|)*|A r m| :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
      _ = axialNormalizedSameSignWeight r m*|C r m| := by
        rw [hC,abs_mul,abs_of_pos hden,← mul_assoc,axialNormalizedSameSignWeight,div_mul_cancel₀ _ hden.ne']
      _ ≤ (2+|(r : ℝ)-(m : ℝ)|)*(e (r-m)*‖w r‖*‖w m‖) :=
        mul_le_mul hwt hInner (abs_nonneg _) (by positivity)
      _ = _ := by dsimp only [q]; rw [Int.cast_sub]; ring
  have hq (j : ℤ) : 0 ≤ q j := mul_nonneg (by positivity) (he j)
  rw [hAnti]
  calc
    _ ≤ ∑ r ∈ J, |∑ m ∈ J, (axialLabelMomentum r+axialLabelMomentum m)*A r m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ J, ∑ m ∈ J, |(axialLabelMomentum r+axialLabelMomentum m)*A r m| :=
      Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ J, ∑ m ∈ J, q (r-m)*‖w r‖*‖w m‖ := Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm => hrow r m hr hm
    _ ≤ (∑' j, q j)*(μ+μ)/2 := finite_axial_lag_pairing_le J J q (fun r => ‖w r‖) (fun r => ‖w r‖) hq (summable_anticoeff e he h)
    _ = _ := by change axialAnticommutatorFirstMoment e*(μ+μ)/2 = axialAnticommutatorFirstMoment e*μ; ring

/-- The first-moment absolute estimate on the full weak graph. The
value may have arbitrary transverse Fourier support. -/
theorem axial_anticommutator_abs_le_first_moment
    (T : CellL2 →L[ℂ] CellL2) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (h : Summable (fun j : ℤ => (1+|(j : ℝ)|)*e j))
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    {S : Set ℤ} (hS : ∀ r ∈ S, r ≠ 0) {u : formGraph 0} (hu : AxialL2SupportedOn S (formGraphValue 0 u)) :
    |axialAnticommutatorValue T u| ≤ axialAnticommutatorFirstMoment e*axialMomentumMass u := by
  classical
  have hfinite (K : ℕ) : |axialAnticommutatorValue T (axialBandGraphProjection K u)| ≤
      axialAnticommutatorFirstMoment e*axialMomentumMass (axialBandGraphProjection K u) := by
    let J := (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (· ∈ S)
    have hJ (r : ℤ) : r ∈ J ↔ r ∈ Set.Icc (-(K : ℤ)) (K : ℤ) ∩ S := by simp [J]
    have hSupp : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 (axialBandGraphProjection K u)) := by
      intro n hn
      exact axialBandGraphProjection_axialSupport_inter K hu n (fun hm => hn ((hJ _).mpr hm))
    rw [← finiteAxialWeightedMass_eq_axialMomentumMass J hSupp]
    exact finite_axial_anticommutator_abs_le_first_moment T e he h hT J (fun r hr => hS r ((hJ r).mp hr).2) hSupp
  have ht : Tendsto (fun K : ℕ => |axialAnticommutatorValue T (axialBandGraphProjection K u)|)
      atTop (𝓝 |axialAnticommutatorValue T u|) :=
    (((continuous_axialAnticommutatorValue T).abs).continuousAt.tendsto.comp (tendsto_axialBandGraphProjection u))
  exact le_of_tendsto_of_tendsto ht (tendsto_const_nhds.mul (tendsto_axialMomentumMass_bandProjection u))
    (Eventually.of_forall hfinite)

end PeriodicAcoustic.Class37
