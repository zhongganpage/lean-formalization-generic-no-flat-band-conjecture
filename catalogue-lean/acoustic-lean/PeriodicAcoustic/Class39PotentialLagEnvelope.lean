import PeriodicAcoustic.Class39OmittedAxialEnvelope
import PeriodicAcoustic.Class37StrongTransverse

/-! The bounded optical potential needs just a summable lag envelope.
Two axial derivatives suffice, independently of all transverse derivatives. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class39

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The potential compression uses the zeroth bound at lag zero and the
inverse square of the physical axial momentum at all other lags. -/
def axialPotentialLagEnvelope (C₀ C₂ : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then C₀ else C₂ / |axialLabelMomentum j|^2

theorem axialPotentialLagEnvelope_nonneg {C₀ C₂ : ℝ} (h₀ : 0 ≤ C₀) (h₂ : 0 ≤ C₂) (j : ℤ) :
    0 ≤ axialPotentialLagEnvelope C₀ C₂ j := by
  unfold axialPotentialLagEnvelope
  split_ifs
  · exact h₀
  · exact div_nonneg h₂ (by positivity)

theorem summable_axialPotentialLagEnvelope (C₀ C₂ : ℝ) :
    Summable (axialPotentialLagEnvelope C₀ C₂) := by
  have hS : Summable (fun j : ℤ => 1/(j : ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  apply (hS.mul_left (C₂/(2*Real.pi)^2)).congr_cofinite
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with j hj
  rw [axialPotentialLagEnvelope,ite_eq_right hj,axialLabelMomentum,sq_abs,mul_one_div,div_div,mul_pow]
  simp only [mul_pow]

private theorem norm_axialPotentialPairing_le (f : Cell → ℂ) (hf : SmoothPeriodicScalar f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (v u : CellL2) :
    ‖inner ℂ v (smoothL2Mul f hf u)‖ ≤ C*‖v‖*‖u‖ := by
  have h : ‖smoothL2Mul f hf‖ ≤ C :=
    smoothL2Mul_opNorm_le_of_pointwise _ _ ((norm_nonneg _).trans (hC 0)) hC
  have hu := ((smoothL2Mul f hf).le_opNorm u).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  exact (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))

/-- The pointwise bounds of a smooth potential and its second axial
derivative control every physical axial multiplier entry. -/
theorem axialProfileMultiplier_inner_le_potentialLagEnvelope
    (U : Cell → ℝ) (hU : Continuous U) (hs : SmoothPeriodicScalar (fun x => (U x : ℂ)))
    {C₀ C₂ : ℝ} (h₀ : ∀ x, |U x| ≤ C₀)
    (h₂ : ∀ x, ‖((scalarMomentum 0)^[2] (fun y => (U y : ℂ))) x‖ ≤ C₂)
    (r m : ℤ) {v u : CellL2} (hv : AxialL2SupportedOn {r} v) (hu : AxialL2SupportedOn {m} u) :
    ‖inner ℂ v (axialProfileMultiplier U hU u)‖ ≤ axialPotentialLagEnvelope C₀ C₂ (r-m)*‖v‖*‖u‖ := by
  let f := fun x => (U x : ℂ)
  rw [axialProfileMultiplier_eq_smooth U hU hs,axialPotentialLagEnvelope]
  change ‖inner ℂ v (smoothL2Mul f hs u)‖ ≤
    (if r-m = 0 then C₀ else C₂ / |axialLabelMomentum (r-m)|^2)*‖v‖*‖u‖
  by_cases h : r-m = 0
  · rw [ite_eq_left h]
    exact norm_axialPotentialPairing_le f hs
      (fun x => by simpa only [f,Complex.norm_real,Real.norm_eq_abs] using h₀ x) v u
  · rw [ite_eq_right h]
    have hpos : 0 < |axialLabelMomentum (r-m)|^2 := by
      apply pow_pos
      apply abs_pos.mpr
      exact mul_ne_zero (by positivity : 2*Real.pi ≠ 0) (by exact_mod_cast h)
    have hderiv := norm_axialPotentialPairing_le ((scalarMomentum 0)^[2] f)
      (smooth_iterate_scalarMomentum_zero hs 2) h₂ v u
    have heq := congrArg norm (inner_smoothL2Mul_iterated_axialMomentum f hs 2 r m hv hu)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs] at heq
    rw [show C₂ / |axialLabelMomentum (r-m)|^2*‖v‖*‖u‖ =
        (C₂*‖v‖*‖u‖) / |axialLabelMomentum (r-m)|^2 by ring]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm,← heq]
    exact hderiv

/-- A single complex height absorbs all omitted fixed scalar corrections
with the stated common bound. The axial cutoff may be chosen afterwards. -/
theorem exists_halfShift_height_for_bounded_correction {a₀ B : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) :
    ∃ τ > 0, ∀ Q : CellL2 →L[ℂ] CellL2, ‖Q‖ ≤ 3*B →
      4*(τ*(2*Real.pi*a₀))⁻¹*‖Q‖ ≤ 1/4 := by
  let c := 2*Real.pi*a₀
  have hc : 0 < c := by dsimp only [c]; positivity
  let τ := (48*B+1)/c
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  refine ⟨τ,hτ,fun Q hQ => ?_⟩
  have hτc : τ*c = 48*B+1 := div_mul_cancel₀ _ hc.ne'
  change 4*(τ*c)⁻¹*‖Q‖ ≤ 1/4
  rw [hτc,show 4*(48*B+1)⁻¹*‖Q‖ = (4*‖Q‖)/(48*B+1) by simp only [div_eq_mul_inv]; ring]
  apply (div_le_iff₀ (by positivity : 0 < 48*B+1)).mpr
  linarith only [hQ]


/-- One common physical omitted-block budget follows directly from zeroth
and fourth derivative bounds for the principal difference and zeroth and
second derivative bounds for its bounded correction. -/
theorem class39OmittedBlocks_lag_data
    (N : ℕ) (s : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hds : SmoothPeriodicScalar (fun x => (d x : ℂ)))
    (hUs : SmoothPeriodicScalar (fun x => (U x : ℂ)))
    {A₀ A₄ C₀ C₂ : ℝ}
    (hA₀ : ∀ x, |d x| ≤ A₀)
    (hA₄ : ∀ x, ‖((scalarMomentum 0)^[4] (fun y => (d y : ℂ))) x‖ ≤ A₄)
    (hC₀ : ∀ x, |U x| ≤ C₀)
    (hC₂ : ∀ x, ‖((scalarMomentum 0)^[2] (fun y => (U y : ℂ))) x‖ ≤ C₂) :
    let eA := axialDerivativeEnvelope A₀ A₄
    let eV := axialPotentialLagEnvelope C₀ C₂
    let e := class39OmittedLagBudget N s eA eV
    let W := class39OmittedBlocks s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU)
    (∀ j, 0 ≤ e j) ∧ Summable e ∧
      ∀ j r, r ∈ omittedAxialLagRows N j → ‖projectedAxialBlock W r (r-j)‖ ≤ e j := by
  dsimp only
  have ha₀ : 0 ≤ A₀ := (abs_nonneg _).trans (hA₀ 0)
  have ha₄ : 0 ≤ A₄ := (norm_nonneg _).trans (hA₄ 0)
  have hc₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hc₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0)
  have ha := axialDerivativeEnvelope_nonneg ha₀ ha₄
  have hc := axialPotentialLagEnvelope_nonneg hc₀ hc₂
  have hs (p : ℕ) (hp : p ≤ 2) := summable_axialDerivativeEnvelope_moment ha₀ ha₄ hp
  refine ⟨class39OmittedLagBudget_nonneg N s _ _ ha hc,
    class39OmittedLagBudget_summable N s _ _ ?_ ?_ (hs 2 le_rfl)
      (summable_axialPotentialLagEnvelope C₀ C₂),?_⟩
  · simpa only [pow_zero,one_mul] using hs 0 (by decide)
  · simpa only [pow_one] using hs 1 (by decide)
  · exact class39OmittedBlock_norm_le N s (axialProfileMultiplier d hd) (axialProfileMultiplier U hU)
      _ _ ha hc (fun r m => axialProfileMultiplier_inner_le_axialDerivativeEnvelope d hd hds hA₀ hA₄ r m)
      (fun r m => axialProfileMultiplier_inner_le_potentialLagEnvelope U hU hUs hC₀ hC₂ r m)

end PeriodicAcoustic.Class39
