import PeriodicAcoustic.Class40UniformShellAverage
import PeriodicAcoustic.Class40HighEnergyShellCompression

/-! Uniform phase selection for the same physical finite matrix while the
transverse principal matrix varies. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Classical ENNReal Topology

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem eventually_uniform_exists_phase_omittedShellCompression_norm_lt_high_energy
    {ι : Type*} (C : ι → Matrix (Fin 2) (Fin 2) ℝ)
    (hCsym : ∀ i j k, C i j k = C i k j)
    {a A L δ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ i (x : TransversePhase), a*(x 0^2+x 1^2) ≤ transverseQuadratic (C i) x)
    (hcap : ∀ i (x : TransversePhase), transverseQuadratic (C i) x ≤ A*(x 0^2+x 1^2))
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀ : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0) :
    ∀ᶠ E : ℝ in atTop, ∀ i, ∃ b ∈ transversePhaseBox (2*Real.pi),
      let χ := constantFiniteHopShellProjection (C i) E L b 0 rows
      let K := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
      ‖χ.comp (K.comp χ)‖ < δ := by
  let c := shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U)
  have hp : 0 < 2*Real.pi := by positivity
  have hs := omittedShellMatrixCoefficientMass_hasSum N z d U hd hU rows
  have havg := eventually_uniform_exists_phase_shellCoefficientMass_lt_high_energy C hCsym ha hp hL hell hcap c
    (shellMatrixCoefficientMass_nonneg rows _) hs.summable
    (omittedShellMatrix_mass_zero_transverse N rows z d U hd hU hd₀ hU₀) (show 0 < δ^2 by positivity)
  filter_upwards [havg] with E hE
  intro i
  obtain ⟨b,hb,hblt⟩ := hE i
  refine ⟨b,hb,?_⟩
  let shell := freeTransverseShell_finite (C i) ha hp (hell i) E L b
  have hphys := constantZeroSlope_omittedShellMatrix_le_shellCoefficientMass (C i) E L b N rows
    shell.toFinset z d U hd hU (fun n => shell.mem_toFinset)
  have hsmall := (ENNReal.ofReal_lt_ofReal_iff (show 0 < δ^2 by positivity)).mp (hphys.trans_lt hblt)
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsmall

end PeriodicAcoustic.Class40
