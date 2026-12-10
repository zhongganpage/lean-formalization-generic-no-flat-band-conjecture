import PeriodicAcoustic.Class71OpticalSliceEnvelopeBound
import PeriodicAcoustic.Class66AxialFourierBudget

/-! The literal axial slice commutator is stable under small
zeroth and fourth axial derivative variations of its coefficients. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class66

attribute [local instance] circleHaarMeasureSpace

private theorem opticalAxialSliceFourierCoeff_sub
    (a b : C(Cell,ℝ)) (y : TransverseCell) (j : ℤ) :
    axialSliceFourierCoeff (a-b : C(Cell,ℝ)) y j =
      axialSliceFourierCoeff a y j-axialSliceFourierCoeff b y j := by
  have hp : Continuous (fun t : UnitAddCircle => axialCirclePoint t y) :=
    continuous_pi fun i => Fin.cases continuous_id (fun _ => continuous_const) i
  have hi (p : C(Cell,ℝ)) : Integrable
      (fun t : UnitAddCircle => fourier (-j) t*(p (axialCirclePoint t y):ℂ)) AddCircle.haarAddCircle :=
    ((fourier (-j)).continuous.mul (Complex.continuous_ofReal.comp (p.continuous.comp hp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [axialSliceFourierCoeff,fourierCoeff,smul_eq_mul,ContinuousMap.sub_apply,Complex.ofReal_sub,mul_sub]
  exact integral_sub (hi a) (hi b)

private theorem opticalAxialSliceCommMatrix_sub
    (a q b r : C(Cell,ℝ)) (y : TransverseCell) (n m : ℤ) :
    opticalAxialSliceCommMatrix (a-b) (q-r) y n m =
      opticalAxialSliceCommMatrix a q y n m-opticalAxialSliceCommMatrix b r y n m := by
  simp only [opticalAxialSliceCommMatrix,opticalAxialSliceFourierCoeff_sub]
  ring

private theorem opticalAxialSliceCommMatrix_norm_le_envelope
    (a q : C(Cell,ℝ)) (y : TransverseCell) (n m : ℤ) :
    ‖opticalAxialSliceCommMatrix a q y n m‖ ≤ opticalAxialSliceCommEnvelope a q (n-m) := by
  refine (opticalAxialSliceCommMatrix_norm_le a q y n m).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (axialSliceFourierCoeff_norm_le_envelope a a.continuous y (n-m)) (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (axialSliceFourierCoeff_norm_le_envelope q q.continuous y (n-m)) (by norm_num)

private theorem opticalAxialSliceCommMatrix_summable_apply
    (a q : C(Cell,ℝ)) (y : TransverseCell) (hS : Summable (opticalAxialSliceCommEnvelope a q))
    (f : OpticalAxialCoefficients) (n : ℤ) :
    Summable (fun m => opticalAxialSliceCommMatrix a q y n m*f m) := by
  let e (m : ℤ) := opticalAxialSliceCommEnvelope a q (n-m)
  have hs : Summable e := hS.comp_injective (fun i j hij => by omega)
  apply Summable.of_norm
  apply (hs.mul_right ‖f‖).of_nonneg_of_le (fun m => norm_nonneg _)
  intro m
  rw [norm_mul]
  exact mul_le_mul (opticalAxialSliceCommMatrix_norm_le_envelope a q y n m)
    (lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) f m)
    (norm_nonneg _) (opticalAxialSliceCommEnvelope_nonneg a q (n-m))

theorem opticalAxialSliceCommOperator_sub_eq
    (a q b r : C(Cell,ℝ)) (y : TransverseCell)
    (ha : Summable (opticalAxialSliceCommEnvelope a q))
    (hb : Summable (opticalAxialSliceCommEnvelope b r))
    (hc : Summable (opticalAxialSliceCommEnvelope (a-b) (q-r))) :
    opticalAxialSliceCommOperator (a-b) (q-r) y hc =
      opticalAxialSliceCommOperator a q y ha-opticalAxialSliceCommOperator b r y hb := by
  ext f n
  rw [sub_apply,lp.coeFn_sub,Pi.sub_apply]
  simp only [opticalAxialSliceCommOperator_apply,opticalAxialSliceCommMatrix_sub,sub_mul]
  exact (opticalAxialSliceCommMatrix_summable_apply a q y ha f n).tsum_sub
    (opticalAxialSliceCommMatrix_summable_apply b r y hb f n)

theorem exists_opticalAxialSliceCommEnvelope_derivative_budget :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a q : C(Cell,ℝ),
      SmoothPeriodicScalar (fun x => (a x:ℂ)) →
      SmoothPeriodicScalar (fun x => (q x:ℂ)) →
      ∀ D : ℝ, 0 ≤ D →
      (∀ x, |a x| ≤ D ∧ |((realCoordinateDeriv 0)^[4]) a x| ≤ D ∧
        |q x| ≤ D ∧ |((realCoordinateDeriv 0)^[4]) q x| ≤ D) →
      Summable (opticalAxialSliceCommEnvelope a q) ∧
        (∑' j, opticalAxialSliceCommEnvelope a q j) ≤ L*D := by
  obtain ⟨K,hK,hBud⟩ := exists_axialSliceEnvelope_weighted_budget 1 1 (by norm_num) (by norm_num)
  let S := 4*Real.pi
  have hS : 0 ≤ S := by unfold S; positivity
  refine ⟨(S+2)*K,by positivity,?_⟩
  intro a q ha hq D hD h
  obtain ⟨hSa,hAb⟩ := hBud a ha a.continuous D hD (fun x => (h x).1) (fun x => (h x).2.1)
  obtain ⟨hSq,hQb⟩ := hBud q hq q.continuous D hD (fun x => (h x).2.2.1) (fun x => (h x).2.2.2)
  let W (j : ℤ) := matchedLagWeight 1 1 j
  have hW (j : ℤ) : |(j:ℝ)| ≤ W j ∧ 1 ≤ W j := by
    unfold W matchedLagWeight
    constructor <;> norm_num <;> nlinarith only [sq_nonneg (j:ℝ),abs_nonneg (j:ℝ)]
  let A (j : ℤ) := W j * axialSliceEnvelope a a.continuous j
  let Q (j : ℤ) := W j * axialSliceEnvelope q q.continuous j
  have hMaj (j : ℤ) : opticalAxialSliceCommEnvelope a q j ≤ S*A j+2*Q j := by
    unfold opticalAxialSliceCommEnvelope A Q
    rw [mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hW j).1 (axialSliceEnvelope_nonneg a a.continuous j)) hS)
      (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (axialSliceEnvelope_nonneg q q.continuous j) (hW j).2) (by norm_num))
  have hM : Summable (fun j => S*A j+2*Q j) := (hSa.mul_left S).add (hSq.mul_left 2)
  have hs := hM.of_nonneg_of_le (opticalAxialSliceCommEnvelope_nonneg a q) hMaj
  refine ⟨hs,(hs.tsum_le_tsum hMaj hM).trans ?_⟩
  rw [(hSa.mul_left S).tsum_add (hSq.mul_left 2),tsum_mul_left,tsum_mul_left]
  calc
    _ ≤ S*(K*D)+2*(K*D) := add_le_add
      (mul_le_mul_of_nonneg_left hAb hS) (mul_le_mul_of_nonneg_left hQb (by norm_num))
    _ = _ := by ring

end PeriodicAcoustic.Class71
