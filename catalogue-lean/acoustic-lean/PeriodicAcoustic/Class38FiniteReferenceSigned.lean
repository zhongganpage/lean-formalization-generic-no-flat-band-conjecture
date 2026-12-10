import PeriodicAcoustic.Class38FiniteBlockInverse
import PeriodicAcoustic.Class37SharpFiniteCutoff
import PeriodicAcoustic.Class37FiniteOuterEstimate

/-! Uniform signed lower bounds in both tails and every nonzero central row. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

def finiteReferenceOrientation (r : ℤ) : ℝ := if 0 < r then 1 else -1

theorem abs_finiteReferenceOrientation (r : ℤ) : |finiteReferenceOrientation r| = 1 := by
  unfold finiteReferenceOrientation
  split <;> norm_num

private theorem signed_centralRow_real (r : ℤ) (hr : r ≠ 0) :
    1 ≤ finiteReferenceOrientation r*(r:ℝ) := by
  unfold finiteReferenceOrientation
  by_cases hs : 0 < r
  · rw [ite_eq_left hs,one_mul]
    exact_mod_cast (show (1:ℤ) ≤ r by omega)
  · rw [ite_eq_right hs,neg_one_mul]
    apply le_neg.mpr
    exact_mod_cast (show r ≤ (-1:ℤ) by omega)

/-- A single central Fourier row sees the exact first derivative
multiplier, including its sign. -/
theorem axialAnticommutatorValue_of_axialProjection_self
    (α : Cell → ℝ) (hα : Continuous α) (r : ℤ) (u : formGraph 0)
    (hu : axialProjection r u = u) :
    axialAnticommutatorValue (axialProfileMultiplier α hα) u =
      (4*Real.pi*(r:ℝ))*(inner ℂ (formGraphValue 0 u)
        (axialProfileMultiplier α hα (formGraphValue 0 u))).re := by
  have h := axialProjection_first_grad 0 r u
  rw [hu] at h
  simp only [Pi.zero_apply,add_zero] at h
  rw [axialAnticommutatorValue,h,map_smul,inner_smul_left,inner_smul_right]
  simp only [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem stationaryFiniteReference_signedGap
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : TransversePhase)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {M N : ℕ}
    (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    (r : FiniteReferenceBlock N) (u : finiteBlockGraph N r) :
    let T := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*(2*Real.pi*a)*‖finiteBlockValue N r u‖^2 ≤
      finiteReferenceOrientation r*(inner ℂ u.1 (T u.1)).im := by
  dsimp only
  rw [stationaryField_linkedPencil_im_diagonal α hα G hG b c hA hB E τ,
    ← axialAnticommutatorValue,finiteBlockValue_apply]
  let x := formGraphValue 0 u.1
  let z := axialAnticommutatorValue (axialProfileMultiplier α hα) u.1
  change τ*(2*Real.pi*a)*‖x‖^2 ≤ finiteReferenceOrientation r*(τ*z)
  suffices h : (2*Real.pi*a)*‖x‖^2 ≤ finiteReferenceOrientation r*z by
    calc
      _ = τ*((2*Real.pi*a)*‖x‖^2) := by ring
      _ ≤ τ*(finiteReferenceOrientation r*z) := mul_le_mul_of_nonneg_left h hτ
      _ = _ := by ring
  have hcast : (M:ℝ)+1 ≤ 2*((N:ℝ)+1) := by exact_mod_cast (show M+1 ≤ 2*(N+1) by omega)
  have hc : (1:ℝ) ≤ 2*((N:ℝ)+1)-(M:ℝ) := by linarith only [hcast]
  have hbase : (2*Real.pi*a)*‖x‖^2 ≤ (2*Real.pi*(2*((N:ℝ)+1)-M)*a)*‖x‖^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*Real.pi by positivity)) ha.le
    simpa only [mul_one] using h
  have hsupp := finiteBlockValue_support N r u
  rw [finiteBlockValue_apply] at hsupp
  rcases finiteReferenceBlock_cases r with hr | hr | hr
  · have h : AxialL2SupportedOn (Iio (-(N:ℤ))) (formGraphValue 0 u.1) := by
      intro n hn
      apply hsupp n
      intro hl
      exact hn ((finiteReferenceLabel_eq_negTail_iff N (n 0)).mp (hr ▸ hl))
    have hl := axialAnticommutatorValue_lower_negative_of_degree hα ha hfloor hdegree hMN.le h
    have hneg : ¬ (0:ℤ) < (r:ℤ) := by omega
    rw [finiteReferenceOrientation,ite_eq_right hneg,neg_one_mul]
    exact hbase.trans hl
  · have h : AxialL2SupportedOn (Ioi (N:ℤ)) (formGraphValue 0 u.1) := by
      intro n hn
      apply hsupp n
      intro hl
      exact hn ((finiteReferenceLabel_eq_posTail_iff N (n 0)).mp (hr ▸ hl))
    have hl := axialAnticommutatorValue_lower_positive_of_degree hα ha hfloor hdegree hMN.le h
    have hpos : (0:ℤ) < (r:ℤ) := by omega
    rw [finiteReferenceOrientation,ite_eq_left hpos,one_mul]
    exact hbase.trans hl
  · have hu : axialProjection (r:ℤ) u.1 = u.1 :=
      (finiteReferenceGraphProjection_central hr u.1).symm.trans (finiteBlockGraph_projection_self N r u)
    have hs := signed_centralRow_real (r:ℤ) (finiteReferenceBlock_ne_zero r)
    have haM := axialProfileMultiplier_re_lower α hα hfloor x
    have hm : 0 ≤ (inner ℂ x (axialProfileMultiplier α hα x)).re :=
      (mul_nonneg ha.le (sq_nonneg _)).trans haM
    rw [show z = (4*Real.pi*((r:ℤ):ℝ))*(inner ℂ x (axialProfileMultiplier α hα x)).re from
      axialAnticommutatorValue_of_axialProjection_self α hα r u.1 hu]
    calc
      _ ≤ (2*Real.pi)*(inner ℂ x (axialProfileMultiplier α hα x)).re := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left haM (show 0 ≤ 2*Real.pi by positivity)
      _ ≤ (4*Real.pi)*(inner ℂ x (axialProfileMultiplier α hα x)).re :=
        mul_le_mul_of_nonneg_right (by linarith only [Real.pi_pos]) hm
      _ ≤ (4*Real.pi*(finiteReferenceOrientation r*((r:ℤ):ℝ)))*
          (inner ℂ x (axialProfileMultiplier α hα x)).re := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*Real.pi by positivity)) hm
      _ = _ := by ring

end PeriodicAcoustic.Class38
