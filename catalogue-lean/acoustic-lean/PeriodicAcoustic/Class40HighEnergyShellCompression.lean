import PeriodicAcoustic.Class40HighEnergyShellAverage
import PeriodicAcoustic.Class39ShellCompression
import PeriodicAcoustic.Class39OpticalCoefficientConvergence

/-! The zero-displacement condition is exactly the absence of transverse
mean in the physical omitted entries. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal Topology

namespace PeriodicAcoustic.Class40

open Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem axialProfileCoeff_zero_transverse_of_sliceMean
    (d : Cell → ℝ) (hd : Continuous d)
    (hMean : ∀ t : UnitAddCircle, opticalTransverseSliceCoeff d t 0 = 0) (n : ℤ) :
    axialProfileCoeff d (Fin.cases n 0) = 0 := by
  rw [axialProfileCoeff,mFourierCoeff_eq_opticalTransverseSliceCoeff d hd n 0,fourierCoeff]
  simp only [hMean,smul_zero,integral_zero]

theorem omittedShellMatrix_mass_zero_transverse
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : Cell → ℝ)
    (hd : Continuous d) (hU : Continuous U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀ : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0) :
    shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U) 0 = 0 := by
  unfold shellMatrixCoefficientMass
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro s _
  have hCoeff : omittedShellMatrixCoeff N z d U r s 0 = 0 := by
    unfold omittedShellMatrixCoeff
    split_ifs
    · rw [mFourierCoeff_axialSliceFourierCoeff d hd,mFourierCoeff_axialSliceFourierCoeff U hU,
        hd₀,hU₀,mul_zero,add_zero]
    · rfl
  rw [hCoeff,norm_zero]
  norm_num

/-- The actual bounded omitted matrix has arbitrarily small physical
compression at some real transverse phase for every sufficiently high energy. -/
theorem eventually_exists_phase_omittedShellCompression_norm_lt_high_energy
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L δ : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : Cell → ℝ) (hd : Continuous d) (hU : Continuous U)
    (hd₀ : ∀ n : ℤ, axialProfileCoeff d (Fin.cases n 0) = 0)
    (hU₀ : ∀ n : ℤ, axialProfileCoeff U (Fin.cases n 0) = 0) :
    ∀ᶠ E : ℝ in atTop, ∃ b ∈ transversePhaseBox (2*Real.pi),
      let χ := constantFiniteHopShellProjection C E L b 0 rows
      let K := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks z (axialProfileMultiplier d hd) (axialProfileMultiplier U hU))
      ‖χ.comp (K.comp χ)‖ < δ := by
  let c := shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z d U)
  have hp : 0 < 2*Real.pi := by positivity
  have hS := omittedShellMatrixCoefficientMass_hasSum N z d U hd hU rows
  have havg := eventually_exists_phase_shellCoefficientMass_lt_high_energy C hCsym ha hp hL hell c
    (shellMatrixCoefficientMass_nonneg rows _) hS.summable
    (omittedShellMatrix_mass_zero_transverse N rows z d U hd hU hd₀ hU₀) (show 0 < δ^2 by positivity)
  filter_upwards [havg] with E hE
  obtain ⟨b,hb,hblt⟩ := hE
  refine ⟨b,hb,?_⟩
  let shell := freeTransverseShell_finite C ha hp hell E L b
  have hphys := constantZeroSlope_omittedShellMatrix_le_shellCoefficientMass C E L b N rows
    shell.toFinset z d U hd hU (fun n => shell.mem_toFinset)
  have hsmall := (ENNReal.ofReal_lt_ofReal_iff (show 0 < δ^2 by positivity)).mp (hphys.trans_lt hblt)
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsmall

end PeriodicAcoustic.Class40
