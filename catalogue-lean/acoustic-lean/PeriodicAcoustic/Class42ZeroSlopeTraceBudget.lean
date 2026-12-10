import PeriodicAcoustic.Class42UniformHighEnergyShell
import PeriodicAcoustic.Class39ShellMatrixMassBound
import PeriodicAcoustic.Class38DegreeTwoBudget

/-! Physical sup bounds supply the common transverse Fourier mass for
the zero-slope finite trace. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.Class42

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem axialSliceEnvelope_le_of_profile_cap
    (d : Cell → ℝ) (hd : Continuous d) {D : ℝ} (hD : 0 ≤ D)
    (hcap : ∀ x, |d x| ≤ D) (j : ℤ) : axialSliceEnvelope d hd j ≤ D := by
  unfold axialSliceEnvelope
  exact (ContinuousMap.norm_le _ hD).mpr (fun y => norm_axialSliceFourierCoeff_le_cap d hcap y j)

/-- The common high-energy phase selection for the actual zero-slope omitted
finite traces uses only physical amplitude bounds and zero transverse means. -/
theorem eventually_uniform_omittedShellCompression_lt_of_profile_caps
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L δ D V : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : ι → Cell → ℝ)
    (hd : ∀ i, Continuous (d i)) (hU : ∀ i, Continuous (U i))
    (hd₀ : ∀ i (n : ℤ), axialProfileCoeff (d i) (Fin.cases n 0) = 0)
    (hU₀ : ∀ i (n : ℤ), axialProfileCoeff (U i) (Fin.cases n 0) = 0)
    (hD : 0 ≤ D) (hV : 0 ≤ V) (hdCap : ∀ i x, |d i x| ≤ D) (hUCap : ∀ i x, |U i x| ≤ V) :
    ∀ᶠ E : ℝ in atTop, ∀ i (B : Set TransversePhase),
      volume B ≤ ENNReal.ofReal ((2*Real.pi)^2/2) →
      ∃ b ∈ transversePhaseBox (2*Real.pi), b ∉ B ∧
        let χ := constantFiniteHopShellProjection C E L b 0 rows
        let K := finiteOmittedAxialMatrix N rows
          (class39OmittedBlocks z (axialProfileMultiplier (d i) (hd i)) (axialProfileMultiplier (U i) (hU i)))
        ‖χ.comp (K.comp χ)‖ < δ := by
  exact eventually_uniform_omittedShellCompression_lt_of_transverse_mass_cap
    C hCsym ha hL hδ hell N rows z d U hd hU hd₀ hU₀
    (fun i => tsum_omittedShellMatrixCoefficientMass_le N z (d i) (U i) (hd i) (hU i) rows hD hV
      (axialSliceEnvelope_le_of_profile_cap (d i) (hd i) hD (hdCap i))
      (axialSliceEnvelope_le_of_profile_cap (U i) (hU i) hV (hUCap i)))

end PeriodicAcoustic.Class42
