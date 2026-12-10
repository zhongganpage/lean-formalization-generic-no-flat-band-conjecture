import PeriodicAcoustic.Class38LayeredBridgeSum
import PeriodicAcoustic.Class38LayeredPhysicalCross
import PeriodicAcoustic.ScalarLimits

/-! Identify the norm-convergent sum of first-channel shifts with the
physical multiplier before and after shell compression. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic.Class38

open Class37

attribute [local instance] circleHaarMeasureSpace
local instance firstChannelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def firstChannelCoordinate : C(Cell, UnitAddCircle) := ⟨fun x => x 1,continuous_apply 1⟩

/-- Multiplication by a continuous envelope in the first transverse variable. -/
def firstChannelMultiplier (γ : C(UnitAddCircle, ℂ)) : CellL2 →L[ℂ] CellL2 :=
  continuousScalarL2Mul (γ.comp firstChannelCoordinate)

theorem firstChannelMultiplier_ae (γ : C(UnitAddCircle, ℂ)) (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), firstChannelMultiplier γ u x = γ (x 1)*u x :=
  continuousScalarL2Mul_ae (γ.comp firstChannelCoordinate) u

private theorem firstChannelCoordinate_fourier (q : ℤ) :
    (fourier q).comp firstChannelCoordinate = mFourier (firstChannelCharacter q) := by
  ext x
  simp [firstChannelCoordinate,firstChannelCharacter,mFourier,Fin.prod_univ_succ]

/-- Absolute Fourier convergence of the continuous envelope gives the
physical operator-norm series of first-channel shifts. -/
theorem hasSum_firstChannelMultiplier (γ : C(UnitAddCircle, ℂ)) (hγ : Summable (fourierCoeff γ)) :
    HasSum (fun q : ℤ => fourierCoeff γ q • characterL2Mul (firstChannelCharacter q))
      (firstChannelMultiplier γ) := by
  let M := continuousScalarL2Mul.comp (ContinuousMap.compCLM ℂ ℂ firstChannelCoordinate)
  have hM (φ : C(UnitAddCircle, ℂ)) : M φ = firstChannelMultiplier φ := rfl
  have hF (q : ℤ) : firstChannelMultiplier (fourier q) = characterL2Mul (firstChannelCharacter q) := by
    rw [firstChannelMultiplier,firstChannelCoordinate_fourier,continuousScalarL2Mul_character]
  refine (M.hasSum (hasSum_fourier_series_of_summable hγ)).congr_fun ?_
  intro q
  rw [map_smul,hM,hF]

/-- The physical multiplier with the layered factor `B` between two shell
projections. The projections may depend on the input and output momenta. -/
def layeredShellBridge (P Q B : CellL2 →L[ℂ] CellL2) (γ : C(UnitAddCircle, ℂ)) : CellL2 →L[ℂ] CellL2 :=
  P.comp (B.comp ((firstChannelMultiplier γ).comp Q))

theorem hasSum_layeredShellBridge (P Q B : CellL2 →L[ℂ] CellL2) (γ : C(UnitAddCircle, ℂ))
    (hγ : Summable (fourierCoeff γ)) :
    HasSum (fun q : ℤ => fourierCoeff γ q • P.comp (B.comp ((characterL2Mul (firstChannelCharacter q)).comp Q)))
      (layeredShellBridge P Q B γ) := by
  let C := ContinuousLinearMap.compL ℂ CellL2 CellL2 CellL2
  let M := (C (P.comp B)).comp (C.flip Q)
  have hM (S : CellL2 →L[ℂ] CellL2) : M S = P.comp (B.comp (S.comp Q)) := rfl
  refine (M.hasSum (hasSum_firstChannelMultiplier γ hγ)).congr_fun ?_
  intro q
  rw [map_smul,hM]

/-- The envelope viewed in square-integrable normalized Haar measure. -/
def firstChannelEnvelopeL2 (γ : C(UnitAddCircle, ℂ)) : LayeredCircleL2 :=
  ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitAddCircle) ℂ γ

private theorem firstChannelFourierCoeff_repr (γ : C(UnitAddCircle, ℂ)) (q : ℤ) :
    fourierBasis.repr (firstChannelEnvelopeL2 γ) q =
      fourierCoeff γ q := by
  exact (fourierBasis_repr _ q).trans (fourierCoeff_toLp γ q)

/-- If every high shift has the reciprocal separation bound, the complete
physical layered bridge is small at rate `(N-1)^(-1/2)`. An extra bounded
perturbation of the bridge contributes its own norm. -/
theorem layeredShellBridge_add_opNorm_le
    (P Q B U : CellL2 →L[ℂ] CellL2) (γ : C(UnitAddCircle, ℂ)) (hγ : Summable (fourierCoeff γ))
    {N : ℕ} (hN : 2 ≤ N) {d μ ε : ℝ} (hd : 2*|d| ≤ N) (hμ : 0 ≤ μ) (hU : ‖U‖ ≤ ε)
    (hhigh : ∀ q : ℤ, q.natAbs < N → fourierCoeff γ q = 0)
    (hhop : ∀ q : ℤ, N ≤ q.natAbs →
      ‖P.comp (B.comp ((characterL2Mul (firstChannelCharacter q)).comp Q))‖ ≤ μ*|(q : ℝ)+d|⁻¹) :
    ‖layeredShellBridge P Q B γ+U‖ ≤
      μ*‖firstChannelEnvelopeL2 γ‖*
        Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹)+ε := by
  let γ₂ := firstChannelEnvelopeL2 γ
  let S := fun q : ℤ => fourierCoeff γ q • P.comp (B.comp ((characterL2Mul (firstChannelCharacter q)).comp Q))
  let C := layeredFourierBridgeWeight N d μ γ₂
  have hC : Summable C := layeredFourierBridgeWeight_summable hN hd μ γ₂
  have hnorm (q : ℤ) : ‖S q‖ ≤ C q := by
    by_cases hi : N ≤ q.natAbs
    · change ‖_ • _‖ ≤ μ*(‖fourierBasis.repr γ₂ q‖*layeredReciprocalTailWeight N d q)
      rw [norm_smul,firstChannelFourierCoeff_repr,layeredReciprocalTailWeight,ite_eq_left hi]
      calc
        _ ≤ ‖fourierCoeff γ q‖ * (μ*|(q : ℝ)+d|⁻¹) :=
          mul_le_mul_of_nonneg_left (hhop q hi) (norm_nonneg _)
        _ = _ := by ring
    · change ‖fourierCoeff γ q • _‖ ≤ μ*(‖fourierBasis.repr γ₂ q‖*layeredReciprocalTailWeight N d q)
      rw [hhigh q (lt_of_not_ge hi),zero_smul,norm_zero,layeredReciprocalTailWeight,ite_eq_right hi,mul_zero,mul_zero]
  have hs : Summable (fun q => ‖S q‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hC
  have hK : ‖layeredShellBridge P Q B γ‖ ≤ ∑' q : ℤ, C q := by
    rw [← (hasSum_layeredShellBridge P Q B γ hγ).tsum_eq]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm hC)
  apply (norm_add_le _ _).trans
  refine add_le_add (hK.trans ?_) hU
  change (∑' q : ℤ, μ*(‖fourierBasis.repr γ₂ q‖*layeredReciprocalTailWeight N d q)) ≤ _
  rw [tsum_mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left (layered_fourierReciprocal_tail_le hN hd γ₂).2 hμ

end PeriodicAcoustic.Class38
