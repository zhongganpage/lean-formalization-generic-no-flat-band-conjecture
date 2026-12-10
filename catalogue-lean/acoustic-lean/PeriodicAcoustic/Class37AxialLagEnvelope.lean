import PeriodicAcoustic.Class37OuterAxialGap
import PeriodicAcoustic.Class37SmoothAxialCoupling

/-! A summable envelope for the actual L² axial multiplier blocks of a
smooth periodic profile. The envelope groups full Fourier coefficients by
their axial frequency and therefore allows arbitrarily many transverse modes. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus ContinuousLinearMap
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class37

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- The ℓ¹ sum of the full Fourier amplitudes with the given axial lag. -/
def axialLagEnvelope (α : Cell → ℝ) (r : ℤ) : ℝ :=
  ∑' n : Index, if n 0 = r then ‖axialProfileCoeff α n‖ else 0

theorem axialLagEnvelope_nonneg (α : Cell → ℝ) (r : ℤ) : 0 ≤ axialLagEnvelope α r :=
  tsum_nonneg (fun n => by split_ifs <;> positivity)

private theorem smooth_iterate_axialMomentum {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (p : ℕ) :
    SmoothPeriodicScalar ((scalarMomentum 0)^[p] f) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_scalarMomentum ih 0

private theorem fourier_iterate_axialMomentum {f : Cell → ℂ} (hf : SmoothPeriodicScalar f)
    (p : ℕ) (n : Index) :
    mFourierCoeff ((scalarMomentum 0)^[p] f) n =
      (((2*Real.pi*(n 0 : ℝ) : ℝ) : ℂ)^p) * mFourierCoeff f n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply',fourier_scalarMomentum (smooth_iterate_axialMomentum hf p) 0,
      scalarDCoeff,ih,pow_succ]
    ring

/-- A smooth physical multiplier has absolutely summable full Fourier
coefficients even after inserting any prescribed axial power. -/
theorem summable_fourierCoeff_axial_moment {f : Cell → ℂ} (hf : SmoothPeriodicScalar f) (p : ℕ) :
    Summable (fun n : Index => |(n 0 : ℝ)|^p * ‖mFourierCoeff f n‖) := by
  let c := (2*Real.pi)^p
  have hc : 0 < c := by dsimp [c]; positivity
  have h := (smooth_iterate_axialMomentum hf p).summable_fourierCoeff_of_lattice 4
    (fourierIndex_summable_real_norm_inv_pow 4 (by decide))
  apply (h.mul_left c⁻¹).congr
  intro n
  rw [fourier_iterate_axialMomentum hf p n,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi),mul_pow]
  change c⁻¹ * ((c*|(n 0 : ℝ)|^p)*‖mFourierCoeff f n‖) = _
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul]

/-- Every weighted axial moment of the lag envelope is summable. -/
theorem summable_axialLagEnvelope_moment (α : Cell → ℝ)
    (hs : SmoothPeriodicScalar (fun x => (α x : ℂ))) (p : ℕ) :
    Summable (fun r : ℤ => |(r : ℝ)|^p * axialLagEnvelope α r) := by
  have h := (summable_fourierCoeff_axial_moment hs p).hasSum.tsum_fiberwise (fun n => n 0)
  apply h.summable.congr
  intro r
  rw [tsum_subtype ((fun n : Index => n 0) ⁻¹' {r})
    (fun n : Index => |(n 0 : ℝ)|^p * ‖mFourierCoeff (fun x => (α x : ℂ)) n‖),
    axialLagEnvelope,← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n 0 = r
  · simp [Set.indicator,hn,axialProfileCoeff]
  · simp [Set.indicator,hn]

private theorem characterL2Mul_apply_norm_le (k : Index) (g : CellL2) :
    ‖characterL2Mul k g‖ ≤ ‖g‖ := by
  have h : ‖characterL2Mul k g‖ ≤ 1*‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [characterL2Mul_ae k g] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (((mFourier k).norm_coe_le_norm x).trans_eq mFourier_norm) (norm_nonneg _)
  rwa [one_mul] at h

private theorem characterL2Mul_axialSupport_singleton (k : Index) {m : ℤ} {g : CellL2}
    (hg : AxialL2SupportedOn {m} g) : AxialL2SupportedOn {m+k 0} (characterL2Mul k g) := by
  intro n hn
  rw [characterL2Mul_coeff]
  apply hg
  intro H
  apply hn
  have h : n 0-k 0 = m := H
  change n 0 = m+k 0
  omega

private theorem inner_characterL2Mul_eq_zero_of_lag_ne (k : Index) {r m : ℤ} {f g : CellL2}
    (hf : AxialL2SupportedOn {r} f) (hg : AxialL2SupportedOn {m} g) (hk : k 0 ≠ r-m) :
    inner ℂ f (characterL2Mul k g) = 0 := by
  apply inner_eq_zero_of_disjoint_axialSupport _ hf (characterL2Mul_axialSupport_singleton k hg)
  rw [Set.disjoint_singleton]
  omega

/-- The exact axial multiplier block from label `m` to `r` is controlled
by the envelope at their difference, with no truncation of the transverse
functions in either sector. -/
theorem axialProfileMultiplier_inner_le_axialLagEnvelope
    (α : Cell → ℝ) (hα : Continuous α) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    (r m : ℤ) {f g : CellL2} (hf : AxialL2SupportedOn {r} f) (hg : AxialL2SupportedOn {m} g) :
    ‖inner ℂ f (axialProfileMultiplier α hα g)‖ ≤ axialLagEnvelope α (r-m)*‖f‖*‖g‖ := by
  let a := axialProfileCoeff α
  have ha : Summable (fun k : Index => ‖a k‖) := by
    simpa only [pow_zero,one_mul,axialProfileCoeff,a] using summable_fourierCoeff_axial_moment hs 0
  have hsum := hasSum_fourierScalarL2Mul ⟨fun x => (α x : ℂ),Complex.continuous_ofReal.comp hα⟩ ha.of_norm
  let L := (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ CellL2 g)
  have hinner : HasSum (fun k => a k * inner ℂ f (characterL2Mul k g))
      (inner ℂ f (axialProfileMultiplier α hα g)) := by
    rw [axialProfileMultiplier_eq_smooth α hα hs]
    have hl := L.hasSum hsum
    change HasSum (fun k : Index => L (a k • characterL2Mul k)) (L (smoothL2Mul _ hs)) at hl
    simpa only [L,smoothL2Mul,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      smul_apply,innerSL_apply_apply,inner_smul_right,smul_eq_mul] using hl
  let b (k : Index) : ℝ := if k 0 = r-m then ‖a k‖ else 0
  have hb (k : Index) : 0 ≤ b k := by dsimp [b]; split_ifs <;> positivity
  have hbs : Summable b := Summable.of_nonneg_of_le hb
    (fun k => by dsimp [b]; split_ifs <;> simp) ha
  have hmajorant (k : Index) : ‖a k * inner ℂ f (characterL2Mul k g)‖ ≤ b k*‖f‖*‖g‖ := by
    by_cases hk : k 0 = r-m
    · simp only [norm_mul,b,ite_eq_left hk]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (characterL2Mul_apply_norm_le k g) (norm_nonneg _))
    · rw [inner_characterL2Mul_eq_zero_of_lag_ne k hf hg hk,mul_zero,norm_zero]
      simp [b,hk]
  have hmaj := (hbs.mul_right ‖f‖).mul_right ‖g‖
  have habs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmajorant hmaj
  rw [← hinner.tsum_eq,axialLagEnvelope,← tsum_mul_right,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hmajorant hmaj)

end PeriodicAcoustic.Class37
