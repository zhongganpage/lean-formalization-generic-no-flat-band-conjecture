import PeriodicAcoustic.Class48PhysicalCertificate
import PeriodicAcoustic.Class37AxialWeightedMass

/-! The exact absolute momentum weight at the half shift persists in
the signed estimate after removing the finite axial restriction. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class48

open Class31 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The physical quadratic form of |D_t+π|. -/
def halfShiftAxialMomentumMass (u : formGraph 0) : ℝ :=
  ∑' n : Index, |halfShiftRowMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2

theorem summable_halfShiftAxialMomentumMass (u : formGraph 0) :
    Summable (fun n : Index => |halfShiftRowMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2) := by
  have hMajor := (summable_axialMomentumMass u).add
    ((hasSum_sq_mFourierCoeff (formGraphValue 0 u)).summable.mul_left Real.pi)
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) _ hMajor
  intro n
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [halfShiftRowMomentum,axialLabelMomentum,abs_of_pos Real.pi_pos] using
    abs_add_le (axialLabelMomentum (n 0)) Real.pi

theorem hasSum_halfShiftAxialLabelWeightedMass (u : formGraph 0) :
    HasSum (fun r : ℤ => |halfShiftRowMomentum r| * ‖axialL2Projection r (formGraphValue 0 u)‖^2)
      (halfShiftAxialMomentumMass u) := by
  apply ((summable_halfShiftAxialMomentumMass u).hasSum.tsum_fiberwise (fun n => n 0)).congr_fun
  intro r
  rw [tsum_subtype ((fun n : Index => n 0) ⁻¹' {r})
      (fun n : Index => |halfShiftRowMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2),
    ← mass_eq_norm,mass,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r <;> simp [Set.indicator,axialL2Projection_coeff,hn]

theorem halfShiftAxialMomentumMass_finite (u : formGraph 0) (J : Finset ℤ)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    halfShiftAxialMomentumMass u =
      ∑ r ∈ J, |halfShiftRowMomentum r| * ‖formGraphValue 0 (axialProjection r u)‖^2 := by
  rw [← (hasSum_halfShiftAxialLabelWeightedMass u).tsum_eq]
  simp only [axialProjection_value]
  apply tsum_eq_sum
  intro r hr
  have hz : axialL2Projection r (formGraphValue 0 u) = 0 := by
    apply mFourierBasis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    rw [mFourierBasis_repr,axialL2Projection_coeff]
    by_cases hn : n 0 = r
    · rw [ite_eq_left hn,hu n (by simpa only [hn,Finset.mem_coe] using hr)]
      simp
    · simp [hn]
  simp [hz]

theorem tendsto_halfShiftAxialMomentumMass_band (u : formGraph 0) :
    Tendsto (fun K : ℕ => halfShiftAxialMomentumMass (axialBandGraphProjection K u)) atTop
      (𝓝 (halfShiftAxialMomentumMass u)) := by
  let F (n : Index) := |halfShiftRowMomentum (n 0)| * ‖mFourierCoeff (formGraphValue 0 u) n‖^2
  let cut (K : ℕ) (n : Index) := if |n 0| ≤ (K : ℤ) then F n else 0
  have hf (n : Index) : 0 ≤ F n := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hpoint (n : Index) : Tendsto (fun K => cut K n) atTop (𝓝 (F n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n 0).natAbs] with K hK
    have he : |n 0| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hK
    simp only [cut,ite_eq_left he]
  have hbound : ∀ᶠ K : ℕ in atTop, ∀ n : Index, ‖cut K n‖ ≤ F n := by
    apply Eventually.of_forall
    intro K n
    unfold cut
    split_ifs
    · rw [Real.norm_of_nonneg (hf n)]
    · simpa only [norm_zero] using hf n
  have ht := tendsto_tsum_of_dominated_convergence (summable_halfShiftAxialMomentumMass u) hpoint hbound
  have hcut (K : ℕ) : (∑' n, cut K n) = halfShiftAxialMomentumMass (axialBandGraphProjection K u) := by
    unfold halfShiftAxialMomentumMass
    apply tsum_congr
    intro n
    rw [axialBandGraphProjection_value_coeff]
    by_cases hn : |n 0| ≤ (K : ℤ) <;> simp [cut,F,hn]
  have hEq : (∑' n, F n) = halfShiftAxialMomentumMass u := rfl
  simpa only [hcut,hEq] using ht

theorem abs_halfShiftRowMomentum (r : ℤ) :
    |halfShiftRowMomentum r| = Real.pi*signedRowOddMomentum r := by
  have hpos : 0 < Real.pi*signedRowOddMomentum r := mul_pos Real.pi_pos (signedRowOddMomentum_pos r)
  have he := halfShiftRowMomentum_signed r
  by_cases hr : 0 ≤ r
  · rw [halfShiftSign,ite_eq_left hr,one_mul] at he
    rw [he,abs_of_pos hpos]
  · rw [halfShiftSign,ite_eq_right hr,neg_one_mul] at he
    rw [abs_of_neg (by linarith only [he,hpos]),he]

/-- The physical signed imaginary pairing has the original τ/100
margin against the full quadratic form of |D_t+π|. -/
theorem signedHalfShiftPencil_weighted_lower_of_degreeTwoCaps
    (α : Cell → ℝ) (hα : Continuous α)
    (hMean : ∀ (r : ℤ) (f : CellL2), AxialL2SupportedOn ({r} : Set ℤ) f →
      (19/20:ℝ)*‖f‖^2 ≤ (inner ℂ f (axialProfileMultiplier α hα f)).re)
    (hLag : ∀ y j, j ≠ 0 → ‖axialSliceFourierCoeff α y j‖ ≤ degreeTwoLagCap j)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i)
    (b c : TransversePhase) (hA : BoundedField (stationaryField α G c))
    (hB : BoundedField (stationaryField 0 G c)) (E : ℝ) (u : formGraph 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I))
    (certificateHeight/100)*halfShiftAxialMomentumMass u ≤ (inner ℂ (halfShiftGraphSign u) (P u)).im := by
  dsimp only
  let P := complexFormPencil (stationaryField α G c) hA E
    (alignedShift (linkedPhase b c 0) (linkedDirection c) ((Real.pi:ℂ)+(certificateHeight:ℂ)*Complex.I))
  let S (K : ℕ) := axialBandGraphProjection K u
  have hT : Tendsto S atTop (𝓝 u) := tendsto_axialBandGraphProjection u
  have hL : Tendsto (fun K => (certificateHeight/100)*halfShiftAxialMomentumMass (S K)) atTop
      (𝓝 ((certificateHeight/100)*halfShiftAxialMomentumMass u)) :=
    tendsto_const_nhds.mul (tendsto_halfShiftAxialMomentumMass_band u)
  have hR : Continuous (fun v : formGraph 0 => (inner ℂ (halfShiftGraphSign v) (P v)).im) :=
    Complex.continuous_im.comp (halfShiftGraphSign_isometry.continuous.inner P.continuous)
  refine le_of_tendsto_of_tendsto' hL (hR.continuousAt.tendsto.comp hT) fun K => ?_
  let J := Finset.Icc (-(K:ℤ)) (K:ℤ)
  have huK : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 (S K)) := by
    intro n hn
    have hnot : ¬ |n 0| ≤ (K:ℤ) := fun he => hn (Finset.mem_Icc.mpr (abs_le.mp he))
    rw [axialBandGraphProjection_value_coeff,ite_eq_right hnot]
  have hFin := signedHalfShiftPencil_finiteWeighted_lower α hα hMean hLag G hG b c hA hB E J (S K) huK
  rw [halfShiftAxialMomentumMass_finite (S K) J huK]
  refine le_trans ?_ hFin
  simp only [Finset.mul_sum,abs_halfShiftRowMomentum,signedRowMargin]
  apply le_of_eq
  exact Finset.sum_congr rfl fun r _ => by ring

end PeriodicAcoustic.Class48
