import PeriodicAcoustic.Class37CentralSectorGauge
import PeriodicAcoustic.Class37AxialOffBlock
import PeriodicAcoustic.Class37TransverseGapResidual

/-! Omission in all shifted transverse fibres gives the gap of the
actual central weak block. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class35 Class43
attribute [local instance] circleHaarMeasureSpace

private theorem central_l2_ext {f g : CellL2} (h : ∀ n, mFourierCoeff f n = mFourierCoeff g n) :
    f = g := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

private theorem chart_axialProjection (k : Phase) (r : ℤ) (u : formGraph 0) :
    fibreChart k (axialProjection r u) = axialFormProjection r (fibreChart k u) := by
  apply formVector_eq_of_val_eq
  rw [chart_value,axialFormProjection_value,chart_value,axialProjection_value]

private theorem axialProjection_fix_of_chart_fix (k : Phase) (r : ℤ) (v : formGraph 0)
    (h : axialFormProjection r (fibreChart k v) = fibreChart k v) : axialProjection r v = v :=
  (fibreChart k).injective ((chart_axialProjection k r v).trans h)

private theorem axialProjection_zero_of_outside_band {N : ℕ} {r : ℤ}
    (hr : r ∉ Finset.Icc (-(N : ℤ)) (N : ℤ)) {x : formGraph 0} (hx : AxialBandSupported N x) :
    axialL2Projection r (formGraphValue 0 x) = 0 := by
  apply central_l2_ext
  intro n
  rw [axialL2Projection_coeff,show mFourierCoeff (0 : CellL2) n = 0 by rw [← coefficientCLM_apply,map_zero]]
  by_cases hn : n 0 = r
  · rw [ite_eq_left hn]
    apply hx n
    by_contra! hle
    rw [hn] at hle
    exact hr (Finset.mem_Icc.mpr (abs_le.mp hle))
  · rw [ite_eq_right hn]

/-- The common gap for finitely many shifted transverse fibres is also the
gap of their actual direct sum on the central axial labels. -/
theorem centralReferenceWeakGap_of_transverse_omission
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (N : ℕ) (b c : TransversePhase) (E : ℝ) {g : ℝ} (hg : 0 < g)
    (hB : BoundedField (stationaryField 0 G c))
    (homit : ∀ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∀ F ∈ Icc (E-g) (E+g),
      ¬ TransverseWeakPresent G (shiftedTransversePhase b c r) F)
    (x : formGraph 0) (hx : axialBandGraphProjection N x = x) (f : CellL2)
    (hweak : ∀ p : formGraph 0, axialBandGraphProjection N p = p →
      inner ℂ p (formPencil (stationaryField 0 G c) hB E (linkedPhase b c 0) x) =
        inner ℂ (formGraphValue 0 p) f) :
    g*‖formGraphValue 0 x‖ ≤ ‖f‖ := by
  let k := linkedPhase b c 0
  let P := axialBandGraphProjection N
  let X := formGraphValue 0 x
  let J := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsector (r : ℤ) (hr : r ∈ J) : g*‖axialL2Projection r X‖ ≤ ‖axialL2Projection r f‖ := by
    let u := fibreChart k x
    let u₂ := transverseSectorRestriction b c r u
    let f₂ := transverseSectorForcing r f
    have hu :
        ∀ v : TransverseFormVector (shiftedTransversePhase b c r),
          transverseWeakForm G v u₂ = inner ℂ v.val (f₂+(E : ℂ) • u₂.val) := by
      intro v₂
      let v := transverseSectorLift b c r v₂
      let p := (fibreChart k).symm v
      have hpv : fibreChart k p = v := (fibreChart k).apply_symm_apply v
      have hpfix : axialProjection r p = p := by
        apply axialProjection_fix_of_chart_fix k r p
        rw [hpv]
        exact axialFormProjection_transverseSectorLift b c r v₂
      have hpBand : P p = p := by
        apply (axialBandGraphProjection_fixed_iff N p).mpr
        intro n hn
        rw [← chart_value k p,hpv]
        apply transverseSectorLift_coeff_eq_zero b c r v₂ n
        intro he
        apply (not_le.mpr hn)
        rw [he]
        exact abs_le.mpr (Finset.mem_Icc.mp hr)
      have hpair := hweak p hpBand
      have hred := transverseReference_axialProjection_pairing G c k hB E r p x
      rw [hpfix] at hred
      rw [hred,inner_formPencil_physical] at hpair
      change weakForm (stationaryField 0 G c) (fibreChart k p) (fibreChart k (axialProjection r x)) -
        (E : ℂ)*inner ℂ (formGraphValue 0 p) (formGraphValue 0 (axialProjection r x)) =
        inner ℂ (formGraphValue 0 p) f at hpair
      rw [← chart_value k p,← chart_value k (axialProjection r x),hpv,
        chart_axialProjection k r x,transverseSectorLift_weakForm G hG,
        transverseSectorLift_inner_state,transverseSectorLift_inner_forcing] at hpair
      rw [inner_add_right,inner_smul_right]
      exact sub_eq_iff_eq_add.mp hpair
    have h := transverseWeak_residual_lower_of_omitted G hG hGsym hGpos
      (shiftedTransversePhase b c r) E hg (homit r hr) u₂ f₂ hu
    rw [norm_transverseSectorRestriction,norm_transverseSectorForcing,axialFormProjection_value,chart_value] at h
    exact h
  have hpoint (r : ℤ) (hr : r ∈ J) :
      g^2 * ‖axialL2Projection r X‖^2 ≤ ‖axialL2Projection r f‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hg.le (norm_nonneg _)) (hsector r hr) 2
  have hsx : (∑ r ∈ J, ‖axialL2Projection r X‖^2) = ‖X‖^2 := by
    rw [← (axialL2Projection_norm_hasSum X).tsum_eq]
    apply (tsum_eq_sum (s := J) ?_).symm
    intro r hr
    rw [axialProjection_zero_of_outside_band hr ((axialBandGraphProjection_fixed_iff N x).mp hx)]
    simp
  have hsf : (∑ r ∈ J, ‖axialL2Projection r f‖^2) ≤ ‖f‖^2 := by
    rw [← (axialL2Projection_norm_hasSum f).tsum_eq]
    exact (axialL2Projection_norm_hasSum f).summable.sum_le_tsum J (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (mul_nonneg hg.le (norm_nonneg _)) (norm_nonneg _)).mp
  calc
    (g*‖X‖)^2 = ∑ r ∈ J, g^2*‖axialL2Projection r X‖^2 := by rw [mul_pow,← Finset.mul_sum,hsx]
    _ ≤ ∑ r ∈ J, ‖axialL2Projection r f‖^2 := Finset.sum_le_sum hpoint
    _ ≤ ‖f‖^2 := hsf

end PeriodicAcoustic.Class37
