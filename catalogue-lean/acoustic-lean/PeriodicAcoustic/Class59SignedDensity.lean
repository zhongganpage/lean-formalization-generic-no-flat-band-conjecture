import PeriodicAcoustic.Class37AxialBandDensity
import PeriodicAcoustic.Class38OuterBridgeEquation
import PeriodicAcoustic.Class59FinitePhysicalSignedForm
import PeriodicAcoustic.Class59PositiveTail

/-! Finite axial signed lower bounds extend to the full form graph.
Finite exterior sums are continuous there and increase to the summable
exterior mass. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class59

open Class37 Class48

theorem axialExteriorTail_eq_finite (J : Finset ℤ) {f : CellL2}
    (hf : AxialL2SupportedOn (J : Set ℤ) f) (width : ℤ) :
    axialExteriorTail width f =
      ∑ n ∈ J, if n < -width ∨ width ≤ n then axialTailTerm f n else 0 := by
  unfold axialExteriorTail
  apply tsum_eq_sum
  intro n hn
  rw [show axialTailTerm f n = 0 by
    rw [axialTailTerm, Class38.axialL2Projection_eq_zero_of_off_support hf hn]
    simp]
  simp

theorem dividedSignedForm_continuous (e : ℝ) (β : TransversePhase) :
    Continuous (dividedSignedForm e β) := by
  exact (Complex.continuous_im.comp
    (halfShiftGraphSign_isometry.continuous.inner (normalizedPencil e β).continuous)).div_const theta

/-- A continuous retained form plus the positive exterior sum passes from
the finite axial band truncations to the full weak graph. -/
theorem add_axialExteriorTail_le_dividedSignedForm_of_finite
    (e : ℝ) (β : TransversePhase) (width : ℤ)
    (L : formGraph 0 → ℝ) (hL : Continuous L)
    (hFinite : ∀ (J : Finset ℤ) (v : formGraph 0),
      AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v) →
      L v + (∑ n ∈ J, if n < -width ∨ width ≤ n then
        axialTailTerm (formGraphValue 0 v) n else 0) ≤ dividedSignedForm e β v)
    (u : formGraph 0) :
    L u + axialExteriorTail width (formGraphValue 0 u) ≤ dividedSignedForm e β u := by
  let T (v : formGraph 0) (n : ℤ) :=
    if n < -width ∨ width ≤ n then axialTailTerm (formGraphValue 0 v) n else 0
  have hT₀ (v : formGraph 0) (n : ℤ) : 0 ≤ T v n := by
    unfold T
    split <;> simp [axialTailTerm_nonneg]
  have hTle (v : formGraph 0) (n : ℤ) : T v n ≤ axialTailTerm (formGraphValue 0 v) n := by
    unfold T
    split <;> simp [axialTailTerm_nonneg]
  have hTs (v : formGraph 0) : Summable (T v) :=
    (summable_axialTailTerm v).of_nonneg_of_le (hT₀ v) (hTle v)
  have hTC (n : ℤ) : Continuous (fun v => T v n) := by
    unfold T
    split
    · exact continuous_const.mul
        (((axialL2Projection n).continuous.comp (formGraphValue 0).continuous).norm.pow 2)
    · exact continuous_const
  have hPartial (E : Finset ℤ) :
      L u + (∑ n ∈ E, T u n) ≤ dividedSignedForm e β u := by
    have hC : Continuous (fun v => L v + ∑ n ∈ E, T v n) :=
      hL.add (continuous_finsetSum E fun n _ => hTC n)
    apply le_of_axialBandGraphProjection_le u hC.continuousAt (dividedSignedForm_continuous e β).continuousAt
    intro K
    let J := Finset.Icc (-(K : ℤ)) (K : ℤ)
    let v := axialBandGraphProjection K u
    have hv : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 v) := by
      intro n hn
      change mFourierCoeff (formGraphValue 0 (axialBandGraphProjection K u)) n = 0
      rw [axialBandGraphProjection_value_coeff,
        ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]
    have hE : (∑ n ∈ E, T v n) ≤ ∑ n ∈ J, T v n := by
      calc
        _ ≤ ∑' n, T v n := (hTs v).sum_le_tsum E (fun n _ => hT₀ v n)
        _ = _ := axialExteriorTail_eq_finite J hv width
    exact (add_le_add (le_refl (L v)) hE).trans (hFinite J v hv)
  change L u + (∑' n, T u n) ≤ dividedSignedForm e β u
  rw [← le_sub_iff_add_le']
  exact (hTs u).tsum_le_of_sum_le (fun E => le_sub_iff_add_le'.mpr (hPartial E))

end PeriodicAcoustic.Class59
