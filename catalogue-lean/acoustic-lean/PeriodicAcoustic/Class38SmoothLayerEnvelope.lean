import PeriodicAcoustic.Class38LayeredPhysicalBridgeSum
import PeriodicAcoustic.Class37AxialSliceFourier
import PeriodicAcoustic.SmoothFourierDecay

/-! Smooth layered envelopes meet the absolute Fourier convergence premise.
The reciprocal estimate gives one cutoff for any fixed norm budget. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class38

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace
local instance smoothLayerEnvelopeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def axialEnvelopeIndex (j : ℤ) : Index := Fin.cases j (fun _ => 0)

private theorem fourierCoeff_axialEnvelope (γ : C(UnitAddCircle, ℂ)) (j : ℤ) :
    mFourierCoeff (fun x : Cell => γ (x 0)) (axialEnvelopeIndex j) = fourierCoeff γ j := by
  let F := fun x : Cell => mFourier (-(axialEnvelopeIndex j)) x * γ (x 0)
  have hF : Continuous F := (mFourier (-(axialEnvelopeIndex j))).continuous.mul
    (γ.continuous.comp (continuous_apply 0))
  change (∫ x, F x) = fourierCoeff γ j
  rw [integral_axialCirclePoint F (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))]
  have hpoint (t : UnitAddCircle) (y : TransverseCell) : F (axialCirclePoint t y) = fourier (-j) t*γ t := by
    simp [F,mFourier,axialEnvelopeIndex,axialCirclePoint,Fin.prod_univ_succ]
  simp_rw [hpoint]
  change (∫ _ : TransverseCell, fourierCoeff γ j) = fourierCoeff γ j
  rw [integral_const,probReal_univ,one_smul]

/-- Smoothness of the periodic real lift implies absolute convergence of
the envelope's one-dimensional complex Fourier series. -/
theorem smooth_layerEnvelope_summable_fourierCoeff (γ : C(UnitAddCircle, ℂ))
    (hγ : ContDiff ℝ ∞ (fun t : ℝ => γ (t : UnitAddCircle))) : Summable (fourierCoeff γ) := by
  have hs : SmoothPeriodicScalar (fun x : Cell => γ (x 0)) := hγ.comp (contDiff_apply ℝ ℝ 0)
  have hinj : Function.Injective axialEnvelopeIndex :=
    fun _ _ h => congrFun h 0
  have hsum := (hs.summable_fourierCoeff_of_lattice 4
    (fourierIndex_summable_real_norm_inv_pow 4 (by decide))).of_norm.comp_injective hinj
  simpa only [Function.comp_def,fourierCoeff_axialEnvelope] using hsum

/-- For any fixed multiplier and envelope bounds, the reciprocal-tail
estimate can be made strictly smaller than a prescribed tolerance, with
one cutoff that works for every larger transverse-frequency bound. -/
theorem exists_layeredBridgeReciprocalCutoff (d μ M : ℝ) (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N ∧ 2*|d| ≤ (N : ℝ) ∧
      μ*M*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹) < ε := by
  let C := 8*(μ*M)^2/ε^2+1
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (max 2 (max (2*|d|) C))
  refine ⟨N₀,fun N hN => ?_⟩
  have hle : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hlt := h₀.trans_le hle
  have h2 : (2 : ℝ) < N := (le_max_left _ _).trans_lt hlt
  have hN2 : 2 ≤ N := by exact_mod_cast h2.le
  have hd : 2*|d| ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hlt.le)
  have hc : C < (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt
  have h1 : 1 ≤ N := by omega
  have hNpos : 0 < ((N-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < N-1 by omega)
  have hmain : 8*(μ*M)^2 < ε^2*((N-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1,Nat.cast_one,mul_comm (ε^2)]
    apply (div_lt_iff₀ (sq_pos_of_pos hε)).mp
    dsimp only [C] at hc
    linarith only [hc]
  refine ⟨hN2,hd, (sq_lt_sq₀ (by positivity) hε.le).mp ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),← div_eq_mul_inv,← mul_div_assoc]
  apply (div_lt_iff₀ hNpos).mpr
  linarith only [hmain]

end PeriodicAcoustic.Class38
