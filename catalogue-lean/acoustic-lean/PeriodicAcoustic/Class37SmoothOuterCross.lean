import PeriodicAcoustic.Class37PhysicalOuterSign
import PeriodicAcoustic.Class37OuterAxialWeights

/-! The crossed signs in the linked axial form cost only a summable first
moment of the axial coupling. Estimates hold on the physical graph, with
unrestricted Fourier labels in the transverse directions. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class43

attribute [local instance] circleHaarMeasureSpace

/-- A summable scalar envelope controls every finite rectangular
matrix of opposite or equal axial labels, independently of its size. -/
theorem finite_axial_lag_pairing_le (J K : Finset ℤ) (q x y : ℤ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hqsum : Summable q) :
    (∑ r ∈ J, ∑ m ∈ K, q (r-m)*x r*y m) ≤
      (∑' j, q j)*((∑ r ∈ J, (x r)^2)+(∑ m ∈ K, (y m)^2))/2 := by
  have hrow (r : ℤ) : (∑ m ∈ K, q (r-m)) ≤ ∑' j, q j := by
    calc
      _ = ∑ i ∈ K.image (fun m : ℤ => r-m), q i := (Finset.sum_image (by
        intro a _ b _ h
        change r-a = r-b at h
        omega)).symm
      _ ≤ _ := hqsum.sum_le_tsum _ (fun i _ => hq i)
  have hcol (m : ℤ) : (∑ r ∈ J, q (r-m)) ≤ ∑' j, q j := by
    calc
      _ = ∑ i ∈ J.image (fun r : ℤ => r-m), q i := (Finset.sum_image (by
        intro a _ b _ h
        change a-m = b-m at h
        omega)).symm
      _ ≤ _ := hqsum.sum_le_tsum _ (fun i _ => hq i)
  have hx : (∑ r ∈ J, ∑ m ∈ K, q (r-m)*(x r)^2) ≤ (∑' j, q j)*(∑ r ∈ J, (x r)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow r) (sq_nonneg _)
  have hy : (∑ r ∈ J, ∑ m ∈ K, q (r-m)*(y m)^2) ≤ (∑' j, q j)*(∑ m ∈ K, (y m)^2) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol m) (sq_nonneg _)
  calc
    _ ≤ ∑ r ∈ J, ∑ m ∈ K, (q (r-m)*(x r)^2+q (r-m)*(y m)^2)/2 := by
      apply Finset.sum_le_sum
      intro r _
      apply Finset.sum_le_sum
      intro m _
      have h := mul_nonneg (hq (r-m)) (sq_nonneg (x r-y m))
      linarith only [h]
    _ = ((∑ r ∈ J, ∑ m ∈ K, q (r-m)*(x r)^2)+(∑ r ∈ J, ∑ m ∈ K, q (r-m)*(y m)^2))/2 := by
      simp only [← Finset.sum_div,Finset.sum_add_distrib]
    _ ≤ _ := by rw [mul_add]; exact div_le_div_of_nonneg_right (add_le_add hx hy) (by norm_num)

private theorem l2_eq_of_modes {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) : f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

/-- Finite axial support decomposes the value into physical single-label
projections with no transverse cutoff. -/
theorem sum_axialL2Projection_of_support (J : Finset ℤ) {f : CellL2}
    (hf : AxialL2SupportedOn (J : Set ℤ) f) : (∑ r ∈ J, axialL2Projection r f) = f := by
  apply l2_eq_of_modes
  intro n
  rw [← coefficientCLM_apply n]
  simp only [map_sum,coefficientCLM_apply,axialL2Projection_coeff]
  by_cases hn : n 0 ∈ J
  · rw [Finset.sum_eq_single_of_mem (n 0) hn]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [hf n hn]
    refine Finset.sum_eq_zero fun r hr => ?_
    have he : n 0 ≠ r := fun h => hn (h.symm ▸ hr)
    simp [he]

/-- A finite axial decomposition of the graph derivative has a scalar
momentum on each axial component. -/
theorem axialGraphGrad_eq_weighted_projection_sum (J : Finset ℤ) {u : formGraph 0}
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    formGraphGrad 0 0 u = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • axialL2Projection r (formGraphValue 0 u) := by
  have hg : AxialL2SupportedOn (J : Set ℤ) (formGraphGrad 0 0 u) := by
    intro n hn
    have h := (mem_formGraph 0 _).mp u.property 0 n
    change mFourierCoeff (formGraphGrad 0 0 u) n = (momentum 0 n 0 : ℂ)*mFourierCoeff (formGraphValue 0 u) n at h
    rw [h,hu n hn,mul_zero]
  rw [← sum_axialL2Projection_of_support J hg]
  apply Finset.sum_congr rfl
  intro r _
  have h := axialProjection_first_grad 0 r u
  rw [axialProjection_grad,axialProjection_value] at h
  simpa [axialLabelMomentum] using h

theorem smul_axialL2Projection_support (f : CellL2) (r : ℤ) (z : ℂ) :
    AxialL2SupportedOn ({r} : Set ℤ) (z • axialL2Projection r f) := by
  intro n hn
  have hn' : n 0 ≠ r := fun h => hn (Set.mem_singleton_iff.mpr h)
  rw [← coefficientCLM_apply,map_smul,coefficientCLM_apply,axialL2Projection_coeff,
    ite_eq_right hn',smul_zero]

/-- Physical squared half-momentum norm on a finite set of axial labels. -/
def finiteAxialWeightedMass (J : Finset ℤ) (f : CellL2) : ℝ :=
  ∑ r ∈ J, ‖(Real.sqrt |axialLabelMomentum r| : ℂ) • axialL2Projection r f‖^2

private theorem axialGeometricWeight_eq_sqrt (r m : ℤ) :
    axialGeometricWeight r m = Real.sqrt |axialLabelMomentum r| * Real.sqrt |axialLabelMomentum m| := by
  rw [axialGeometricWeight,abs_mul,Real.sqrt_mul (abs_nonneg _)]

private theorem axialLabelMomentum_ne_zero {N : ℕ} {r : ℤ} (hr : N+1 ≤ r.natAbs) :
    axialLabelMomentum r ≠ 0 := by
  have hr' : r ≠ 0 := by intro h; simp [h] at hr
  unfold axialLabelMomentum
  exact mul_ne_zero (by positivity) (by exact_mod_cast hr')

/-- This form is the real operator part of the imaginary-height axial
pencil. Its imaginary cross pairing appears in the signed test. -/
def axialRealCrossForm (T : CellL2 →L[ℂ] CellL2) (τ : ℝ) (v u : formGraph 0) : ℂ :=
  inner ℂ (formGraphGrad 0 0 v) (T (formGraphGrad 0 0 u)) -
    (τ^2 : ℂ)*inner ℂ (formGraphValue 0 v) (T (formGraphValue 0 u))

/-- The tapered first-moment bound for shifts crossing the two outer signs. -/
def axialOuterCrossEnvelope (N : ℕ) (e : ℤ → ℝ) (j : ℤ) : ℝ :=
  if 2*(N+1) ≤ j.natAbs then (Real.pi+1/(4*Real.pi))*|(j : ℝ)| * e j else 0

/-- With heights at most `N+1`, a bounded axial multiplier with a first
moment envelope gives the physical opposite-sign weak form bound. -/
theorem finite_axialRealCrossForm_le {T : CellL2 →L[ℂ] CellL2} (e : ℤ → ℝ) (he : ∀ j, 0 ≤ e j)
    (hT : ∀ (r m : ℤ) {f g : CellL2}, AxialL2SupportedOn ({r} : Set ℤ) f →
      AxialL2SupportedOn ({m} : Set ℤ) g → ‖inner ℂ f (T g)‖ ≤ e (r-m)*‖f‖*‖g‖)
    {N : ℕ} {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : τ ≤ (N : ℝ)+1)
    (hMoment : Summable (axialOuterCrossEnvelope N e)) (J K : Finset ℤ)
    (hJ : ∀ r ∈ J, N+1 ≤ r.natAbs) (hK : ∀ m ∈ K, N+1 ≤ m.natAbs)
    (hOpp : ∀ r ∈ J, ∀ m ∈ K, (r < 0 ∧ 0 < m) ∨ (m < 0 ∧ 0 < r))
    {v u : formGraph 0} (hv : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v))
    (hu : AxialL2SupportedOn (K : Set ℤ) (formGraphValue 0 u)) :
    ‖axialRealCrossForm T τ v u‖ ≤
      (∑' j, axialOuterCrossEnvelope N e j)*
        (finiteAxialWeightedMass J (formGraphValue 0 v)+finiteAxialWeightedMass K (formGraphValue 0 u))/2 := by
  let X (r : ℤ) := axialL2Projection r (formGraphValue 0 v)
  let Y (m : ℤ) := axialL2Projection m (formGraphValue 0 u)
  let x (r : ℤ) := (Real.sqrt |axialLabelMomentum r| : ℂ) • X r
  let y (m : ℤ) := (Real.sqrt |axialLabelMomentum m| : ℂ) • Y m
  let c (r m : ℤ) : ℝ := axialLabelMomentum r * axialLabelMomentum m-τ^2
  have hV : formGraphValue 0 v = ∑ r ∈ J, X r := (sum_axialL2Projection_of_support J hv).symm
  have hU : formGraphValue 0 u = ∑ m ∈ K, Y m := (sum_axialL2Projection_of_support K hu).symm
  have hDv : formGraphGrad 0 0 v = ∑ r ∈ J, (axialLabelMomentum r : ℂ) • X r :=
    axialGraphGrad_eq_weighted_projection_sum J hv
  have hDu : formGraphGrad 0 0 u = ∑ m ∈ K, (axialLabelMomentum m : ℂ) • Y m :=
    axialGraphGrad_eq_weighted_projection_sum K hu
  have hForm : axialRealCrossForm T τ v u = ∑ r ∈ J, ∑ m ∈ K, (c r m : ℂ)*inner ℂ (X r) (T (Y m)) := by
    unfold axialRealCrossForm
    rw [hDv,hDu,hV,hU]
    simp only [map_sum,map_smul]
    simp only [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro m _
    push_cast [c]
    ring
  have hrow (r m : ℤ) (hr : r ∈ J) (hm : m ∈ K) :
      ‖(c r m : ℂ)*inner ℂ (X r) (T (Y m))‖ ≤ axialOuterCrossEnvelope N e (r-m)*‖x r‖*‖y m‖ := by
    have hR := hJ r hr
    have hM := hK m hm
    have hOM := hOpp r hr m hm
    let A := axialGeometricWeight r m
    have hA : 0 < A := by
      change 0 < Real.sqrt |axialLabelMomentum r * axialLabelMomentum m|
      exact Real.sqrt_pos.mpr (abs_pos.mpr (mul_ne_zero (axialLabelMomentum_ne_zero hR) (axialLabelMomentum_ne_zero hM)))
    have hC : |c r m| ≤ axialNormalizedCrossWeight τ r m * A := by
      calc
        _ ≤ |axialLabelMomentum r * axialLabelMomentum m|+τ^2 := by
          have h := abs_sub_le (axialLabelMomentum r*axialLabelMomentum m) 0 (τ^2)
          rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (sq_nonneg τ)] at h
          exact h
        _ = A^2+τ^2 := by rw [show A^2 = |axialLabelMomentum r*axialLabelMomentum m| from Real.sq_sqrt (abs_nonneg _)]
        _ = _ := by change _ = (A+τ^2/A)*A; rw [add_mul,div_mul_cancel₀ _ hA.ne']; ring
    have hsep := opposite_outer_separation hR hM hOM
    have hscale := axialNormalizedCrossWeight_le_of_height_le hR hM hτ₀ hτ hOM
    have hfactor : |c r m| * e (r-m) ≤ axialOuterCrossEnvelope N e (r-m)*A := by
      rw [axialOuterCrossEnvelope,ite_eq_left hsep,Int.cast_sub]
      calc
        _ ≤ (axialNormalizedCrossWeight τ r m*A)*e (r-m) := mul_le_mul_of_nonneg_right hC (he _)
        _ ≤ (((Real.pi+1/(4*Real.pi))*|(r : ℝ)-(m : ℝ)|)*A)*e (r-m) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hA.le) (he _)
        _ = _ := by ring
    have hPair := hT r m (by simpa only [X,one_smul] using smul_axialL2Projection_support (formGraphValue 0 v) r 1)
      (by simpa only [Y,one_smul] using smul_axialL2Projection_support (formGraphValue 0 u) m 1)
    calc
      _ = |c r m| * ‖inner ℂ (X r) (T (Y m))‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      _ ≤ |c r m| * (e (r-m)*‖X r‖*‖Y m‖) := mul_le_mul_of_nonneg_left hPair (abs_nonneg _)
      _ = (|c r m| * e (r-m))*‖X r‖*‖Y m‖ := by ring
      _ ≤ (axialOuterCrossEnvelope N e (r-m)*A)*‖X r‖*‖Y m‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by
        dsimp only [A,x,y]
        rw [axialGeometricWeight_eq_sqrt]
        simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
  have hNonneg (j : ℤ) : 0 ≤ axialOuterCrossEnvelope N e j := by
    unfold axialOuterCrossEnvelope
    split_ifs
    · exact mul_nonneg (by positivity) (he j)
    · exact le_rfl
  rw [hForm]
  calc
    _ ≤ ∑ r ∈ J, ‖∑ m ∈ K, (c r m : ℂ)*inner ℂ (X r) (T (Y m))‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ J, ∑ m ∈ K, ‖(c r m : ℂ)*inner ℂ (X r) (T (Y m))‖ :=
      Finset.sum_le_sum fun r _ => norm_sum_le _ _
    _ ≤ ∑ r ∈ J, ∑ m ∈ K, axialOuterCrossEnvelope N e (r-m)*‖x r‖*‖y m‖ :=
      Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun m hm => hrow r m hr hm
    _ ≤ _ := finite_axial_lag_pairing_le J K _ (fun r => ‖x r‖) (fun m => ‖y m‖) hNonneg hMoment

end PeriodicAcoustic.Class37
