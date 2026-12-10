import PeriodicAcoustic.Class41EnergyWeakOptical
import PeriodicAcoustic.Class41OpticalFreeResidual
import PeriodicAcoustic.ConstantTensor

/-! The normalized rank-one weak fibre supplies the bounded Fourier
residual needed for the high-energy phase-width estimate. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace ENNReal

namespace PeriodicAcoustic.Class41

open Class38

attribute [local instance] circleHaarMeasureSpace
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem exists_unit_representative (x : Cell) :
    ∃ y : Phase, torusProjection y = x ∧ y 0 ∈ Icc (0:ℝ) 1 := by
  let R (i : Fin 3) := AddCircle.equivIoc (1:ℝ) 0 (x i)
  refine ⟨fun i => (R i : ℝ), ?_, ⟨(R 0).2.1.le, by simpa only [zero_add] using (R 0).2.2⟩⟩
  funext i
  exact AddCircle.coe_equivIoc

private theorem rankOneAxial_mode_test (k : Phase) (n : Index) (u : FormVector k) :
    weakForm (rankOneAxialField 1) (modeVector k n) u =
      ((momentum k n 0)^2 : ℂ)*inner ℂ (modeVector k n).val u.val := by
  let A (i j : Fin 3) : ℝ := if i = 0 ∧ j = 0 then 1 else 0
  have hA (i j : Fin 3) : A i j = A j i := by simp only [A,and_comm]
  have hField : (constantTensor A hA).field = rankOneAxialField 1 := by
    funext x i j
    rw [constantTensor_field]
    rfl
  rw [← hField,constantTensor_mode_test]
  simp [constantModeEnergy,A,Fin.sum_univ_three,pow_two]

/-- The rank-one normalized weak fibre produces an ordinary Fourier
coefficient row, even though its padded principal matrix is degenerate. -/
theorem exists_rankOneAxial_coefficients_of_present
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ)
    (h : PresentWithPotential (rankOneAxialField 1) W k E) :
    ∃ u : CellL2, u ≠ 0 ∧
      DiagonalResidualRow mFourierBasis (fun n => (momentum k n 0)^2) W E u 0 := by
  obtain ⟨u,hu,hEq⟩ := h
  refine ⟨u.val,hu,fun n => ?_⟩
  have hmode := hEq (modeVector k n)
  rw [rankOneAxial_mode_test] at hmode
  change ((momentum k n 0)^2 : ℂ)*inner ℂ (mFourierBasis n) u.val +
    inner ℂ (mFourierBasis n) (W u.val) = (E : ℂ)*inner ℂ (mFourierBasis n) u.val at hmode
  simp only [← HilbertBasis.repr_apply_apply] at hmode
  simp only [Complex.ofReal_sub,Complex.ofReal_pow,map_zero,lp.coeFn_zero,Pi.zero_apply]
  linear_combination hmode

/-- One uniform radius controls the free resonance necessary for a
physical weak state in the rank-one channel at every admissible high
energy and every actual spectral parameter in the window. -/
theorem exists_rankOneEnergy_freeRadius (F B : ℝ → ℝ) {Bmax Flo Fhi L : ℝ}
    (hF : ContDiff ℝ ∞ F) (hB : ContDiff ℝ ∞ B)
    (hFper : Function.Periodic F 1) (hBper : Function.Periodic B 1)
    (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmaxPos : 0 < Bmax) (hB0 : ∀ z, 0 ≤ B z) (hBmax : ∀ z, B z ≤ Bmax)
    (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ q E : ℝ, 0 < E → q^2*Bmax ≤ E/2 →
      ∀ (l : ℝ), |l-E| ≤ L → ∀ (k : Phase)
      (hV : BoundedPotential (axialProfile (fun z => q^2*B z))),
      PresentWithPotential (rankOneAxialField (axialProfile F))
        (potentialOperator _ hV) k l →
      let e := E*opticalLength F (layeredEnergyWeight B (q^2/E))^2
      ∃ j : ℤ, |(k 0+2*Real.pi*(j:ℝ))^2-e| ≤ K := by
  obtain ⟨K,hK,hBound⟩ := exists_uniform_layeredEnergyWindowCorrection_bound
    F B hF hB hFlo hFbounds hBmaxPos hB0 hBmax hL
  refine ⟨K+1,by positivity,?_⟩
  intro q E hE hq l hl k hV hPresent
  let C := layeredEnergyWeight B (q^2/E)
  have hFpos z := hFlo.trans_le (hFbounds z).1
  have hqE : (q^2/E)*Bmax ≤ 1/2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hE).mpr
    linarith
  have hWeight (z : ℝ) : 0 < C z :=
    (by norm_num : (0 : ℝ) < 1/2).trans_le
      (layeredEnergyWeight_bounds (div_nonneg (sq_nonneg _) hE.le) hB0 hBmax hqE z).1
  let chart := layeredEnergyOpticalChart F B (q^2/E) hF hB hFper hBper hFpos hWeight
  let e := E*opticalLength F C^2
  obtain ⟨_,W,hTransport,hSym⟩ := layeredEnergy_rankOne_present_normalized
    F B hF hB hFper hBper hFpos hE hWeight l
  have hW : ‖W‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hSym u] with x hx
    obtain ⟨y,hy,hy0⟩ := exists_unit_representative x
    rw [hx y hy,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound q E hE hq chart (y 0) hy0 l hl) (norm_nonneg _)
  obtain ⟨u,hu,hRow⟩ := exists_rankOneAxial_coefficients_of_present W k e ((hTransport k).mp hPresent)
  obtain ⟨n,hn⟩ := exists_diagonal_mode_near_of_residual_zero mFourierBasis _ W e
    (lt_of_le_of_lt hW (lt_add_one K)) hu hRow
  exact ⟨n 0,by simpa only [momentum,add_comm] using hn⟩

end PeriodicAcoustic.Class41
