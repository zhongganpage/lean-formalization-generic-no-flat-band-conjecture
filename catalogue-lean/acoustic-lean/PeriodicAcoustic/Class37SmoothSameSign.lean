import PeriodicAcoustic.Class37SmoothOuterCross
import PeriodicAcoustic.Class37AxialBandDensity

/-! The same-sign axial anticommutator with a summable quadratic lag
envelope. The estimates use finite axial projections and the physical
L² norm, with no finite support assumption on the multiplier. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The quadratic-moment error after normalizing by the square roots of
the two exterior axial momenta. -/
def axialSameSignError (N : ℕ) (e : ℤ → ℝ) : ℝ :=
  (∑' j : ℤ, |(j : ℝ)|^2 * e j)/(4*((N : ℝ)+1)^2)

theorem axialSameSignError_nonneg (N : ℕ) (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) :
    0 ≤ axialSameSignError N e :=
  div_nonneg (tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (he j)) (by positivity)

theorem tendsto_axialSameSignError (e : ℤ → ℝ) :
    Tendsto (fun N : ℕ => axialSameSignError N e) atTop (𝓝 0) := by
  have hge (N : ℕ) : (N : ℝ) ≤ 4*((N : ℝ)+1)^2 := by
    nlinarith only [sq_nonneg (N : ℝ), Nat.cast_nonneg (α := ℝ) N]
  have hden : Tendsto (fun N : ℕ => 4*((N : ℝ)+1)^2) atTop atTop :=
    tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hden
  simpa only [Function.comp_def,axialSameSignError,div_eq_mul_inv,mul_zero] using
    (tendsto_const_nhds (x := ∑' j : ℤ, |(j : ℝ)|^2 * e j)).mul hinv

/-- Real value of the physical axial anticommutator on the diagonal. -/
def axialAnticommutatorValue (T : CellL2 →L[ℂ] CellL2) (u : formGraph 0) : ℝ :=
  (inner ℂ (formGraphGrad 0 0 u) (T (formGraphValue 0 u))).re +
    (inner ℂ (formGraphValue 0 u) (T (formGraphGrad 0 0 u))).re

theorem continuous_axialAnticommutatorValue (T : CellL2 →L[ℂ] CellL2) :
    Continuous (axialAnticommutatorValue T) := by
  unfold axialAnticommutatorValue
  exact (Complex.continuous_re.comp ((formGraphGrad 0 0).continuous.inner
    (T.continuous.comp (formGraphValue 0).continuous))).add
    (Complex.continuous_re.comp ((formGraphValue 0).continuous.inner
      (T.continuous.comp (formGraphGrad 0 0).continuous)))

private theorem norm_sq_axialWeightedProjection_sum (J : Finset ℤ) (z : ℤ → ℂ) (f : CellL2) :
    ‖∑ r ∈ J, z r • axialL2Projection r f‖^2 = ∑ r ∈ J, ‖z r • axialL2Projection r f‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.sum_eq_single_of_mem r hr,← RCLike.re_eq_complex_re,← norm_sq_eq_re_inner (𝕜 := ℂ)]
  intro m _ hmr
  have hd : Disjoint ({r} : Set ℤ) ({m} : Set ℤ) := by
    simpa only [Set.disjoint_singleton_left,Set.mem_singleton_iff] using Ne.symm hmr
  rw [inner_eq_zero_of_disjoint_axialSupport hd (smul_axialL2Projection_support f r (z r))
    (smul_axialL2Projection_support f m (z m)),Complex.zero_re]

private theorem axialLabelMomentum_abs_lower {N : ℕ} {r : ℤ} (hr : N+1 ≤ r.natAbs) :
    2*Real.pi*((N : ℝ)+1) ≤ |axialLabelMomentum r| := by
  have h := (Nat.cast_le (α := ℝ)).mpr hr
  have h' : (N : ℝ)+1 ≤ |(r : ℝ)| := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] using h
  rw [axialLabelMomentum,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

/-- On finite outer axial support the signed anticommutator controls the
full weighted mass. The only off-diagonal hypothesis is a summable
second moment of the axial multiplier envelope. -/
theorem finite_axial_anticommutator_lower_of_lag_envelope
    (T : CellL2 →L[ℂ] CellL2) {a : ℝ} (hFloor : ∀ f : CellL2, a*‖f‖^2 ≤ (inner ℂ f (T f)).re)
    (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j) (hMoment : Summable (fun j : ℤ => |(j : ℝ)|^2*e j))
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    {N : ℕ} (σ : ℝ) (J : Finset ℤ) (houter : ∀ r ∈ J, N+1 ≤ r.natAbs)
    (hsign : ∀ r ∈ J, σ*axialLabelMomentum r = |axialLabelMomentum r|)
    {u : formGraph 0} (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    (2*a-axialSameSignError N e)*finiteAxialWeightedMass J (formGraphValue 0 u) ≤
      σ*axialAnticommutatorValue T u := by
  let f := formGraphValue 0 u
  let p (r : ℤ) := |axialLabelMomentum r|
  let X (r : ℤ) := axialL2Projection r f
  let w (r : ℤ) := (Real.sqrt (p r) : ℂ) • X r
  let W : CellL2 := ∑ r ∈ J, w r
  let μ := finiteAxialWeightedMass J f
  let d : ℝ := 4*((N : ℝ)+1)^2
  let q (j : ℤ) : ℝ := (|(j : ℝ)|^2*e j)/d
  let R (r m : ℤ) := axialNormalizedSameSignWeight r m-2
  let C (r m : ℤ) := (inner ℂ (w r) (T (w m))).re
  let Err : ℝ := ∑ r ∈ J, ∑ m ∈ J, R r m*C r m
  have hd : 0 < d := by dsimp [d]; positivity
  have hq (j : ℤ) : 0 ≤ q j := div_nonneg (mul_nonneg (sq_nonneg _) (he j)) hd.le
  have hqsum : Summable q := hMoment.div_const d
  have hqEq : (∑' j, q j) = axialSameSignError N e := by
    simp only [q,axialSameSignError,d,tsum_div_const]
  have hp (r : ℤ) (hr : r ∈ J) : 0 < p r := by
    exact (show 0 < 2*Real.pi*((N : ℝ)+1) by positivity).trans_le (axialLabelMomentum_abs_lower (houter r hr))
  have hW : ‖W‖^2 = μ := norm_sq_axialWeightedProjection_sum J (fun r => (Real.sqrt (p r) : ℂ)) f
  have hf : f = ∑ r ∈ J, X r := (sum_axialL2Projection_of_support J hu).symm
  have hDf := axialGraphGrad_eq_weighted_projection_sum J hu
  have hGeom (r m : ℤ) :
      axialGeometricWeight r m = Real.sqrt (p r) * Real.sqrt (p m) := by
    rw [axialGeometricWeight,abs_mul,Real.sqrt_mul (abs_nonneg _)]
  have hC (r m : ℤ) : C r m = axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re := by
    rw [hGeom]
    simp only [C,w,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hrow (r m : ℤ) (hr : r ∈ J) (hm : m ∈ J) : |R r m*C r m| ≤
      q (r-m)*‖w r‖*‖w m‖ := by
    have hR := axialNormalizedSameSignWeight_sub_two_bounds (houter r hr) (houter m hm)
    have hInner : |C r m| ≤ e (r-m)*‖w r‖*‖w m‖ :=
      (Complex.abs_re_le_norm _).trans (hT r m (smul_axialL2Projection_support f r _)
        (smul_axialL2Projection_support f m _))
    rw [abs_mul,abs_of_nonneg hR.1]
    calc
      _ ≤ (|(r : ℝ)-(m : ℝ)|^2/d)*(e (r-m)*‖w r‖*‖w m‖) :=
        mul_le_mul hR.2 hInner (abs_nonneg _) (div_nonneg (sq_nonneg _) hd.le)
      _ = _ := by simp only [q,Int.cast_sub]; ring
  have hErrRows : |Err| ≤ axialSameSignError N e*μ := by
    calc
      _ ≤ ∑ r ∈ J, |∑ m ∈ J, R r m*C r m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, ∑ m ∈ J, |R r m*C r m| := Finset.sum_le_sum fun r _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ J, ∑ m ∈ J, q (r-m)*‖w r‖*‖w m‖ :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm => hrow r m hr hm
      _ ≤ (∑' j, q j)*(μ+μ)/2 :=
        finite_axial_lag_pairing_le J J q (fun r => ‖w r‖) (fun r => ‖w r‖) hq hqsum
      _ = _ := by rw [hqEq]; ring
  have hAnti :
      σ*axialAnticommutatorValue T u =
      ∑ r ∈ J, ∑ m ∈ J, (p r+p m)*(inner ℂ (X r) (T (X m))).re := by
    change formGraphGrad 0 0 u = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • X r at hDf
    change σ*((inner ℂ (formGraphGrad 0 0 u) (T f)).re+
      (inner ℂ f (T (formGraphGrad 0 0 u))).re) = _
    rw [hDf,hf]
    simp only [map_sum,map_smul]
    simp only [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [p,← hsign r hr,← hsign m hm]
    ring
  have hRewrite : (∑ r ∈ J, ∑ m ∈ J, (p r+p m)*(inner ℂ (X r) (T (X m))).re) =
      2*(inner ℂ W (T W)).re+Err := by
    simp only [W,Err,map_sum]
    simp only [sum_inner]
    simp only [inner_sum,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro m hm
    change (p r+p m)*(inner ℂ (X r) (T (X m))).re = 2*C r m+R r m*C r m
    rw [hC]
    dsimp only [R]
    rw [show 2*(axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re)+
        (axialNormalizedSameSignWeight r m-2)*(axialGeometricWeight r m*(inner ℂ (X r) (T (X m))).re) =
      (axialNormalizedSameSignWeight r m*axialGeometricWeight r m)*(inner ℂ (X r) (T (X m))).re from by ring]
    have hG : 0 < axialGeometricWeight r m := by
      rw [hGeom]
      exact mul_pos (Real.sqrt_pos.mpr (hp r hr)) (Real.sqrt_pos.mpr (hp m hm))
    rw [axialNormalizedSameSignWeight,div_mul_cancel₀ _ hG.ne']
  rw [hAnti,hRewrite]
  have hLo := hFloor W
  rw [hW] at hLo
  have hErr : -(axialSameSignError N e*μ) ≤ Err := (neg_le_neg hErrRows).trans (neg_abs_le _)
  change (2*a-axialSameSignError N e)*μ ≤ _
  linarith only [hLo,hErr]

/-- On one finite outer band, weighted mass dominates the physical
value norm with the lower bound on exterior axial momentum. -/
theorem finiteAxialWeightedMass_lower {N : ℕ} (J : Finset ℤ) (houter : ∀ r ∈ J, N+1 ≤ r.natAbs)
    {f : CellL2} (hf : AxialL2SupportedOn (J : Set ℤ) f) :
    (2*Real.pi*((N : ℝ)+1))*‖f‖^2 ≤ finiteAxialWeightedMass J f := by
  conv_lhs => rw [← sum_axialL2Projection_of_support J hf]
  rw [show ‖∑ r ∈ J, axialL2Projection r f‖^2 = ∑ r ∈ J, ‖axialL2Projection r f‖^2 from by
    simpa only [one_smul] using norm_sq_axialWeightedProjection_sum J (fun _ => (1 : ℂ)) f,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hν := axialLabelMomentum_abs_lower (houter r hr)
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_right hν (sq_nonneg _)

end PeriodicAcoustic.Class37
