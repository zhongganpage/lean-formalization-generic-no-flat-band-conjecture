import PeriodicAcoustic.Class39ShellAverage
import PeriodicAcoustic.Class39ShellMatrixMultiplicity
import PeriodicAcoustic.Class39ShellMatrixParseval

/-! Smallness of the physical finite crossing operator on a free transverse
shell, with a phase chosen separately for each energy. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical ENNReal Topology

namespace PeriodicAcoustic.Class39

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) :=
  inferInstanceAs (MeasureTheory.IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A uniform Parseval bound and fixed joint coefficient convergence give
a physical shell compression of arbitrarily small norm, at every energy.
The cutoff, shell width and complex axial phase are held fixed. -/
theorem eventually_exists_phase_omittedShellCompression_norm_lt
    {ι : Type*} (l : Filter ι)
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {a L δ H : ℝ} (ha : 0 < a) (hL : 0 < L) (hδ : 0 < δ) (hH : 0 ≤ H)
    (hell : ∀ x : TransversePhase, a*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (N : ℕ) (rows : Finset ℤ) (z : ℂ) (d U : ι → Cell → ℝ)
    (hd : ∀ j, Continuous (d j)) (hU : ∀ j, Continuous (U j))
    (hd₀ : ∀ n : Index, Tendsto
      (fun j => mFourierCoeff (fun x => (d j x : ℂ)) n) l (𝓝 0))
    (hU₀ : ∀ n : Index, Tendsto
      (fun j => mFourierCoeff (fun x => (U j x : ℂ)) n) l (𝓝 0))
    (hmass : ∀ j, (∑ r ∈ rows, ∑ s ∈ rows,
      ‖(omittedShellMatrixEnvelope N z (d j) (U j) (hd j) (hU j) r s).toLp 2
        MeasureTheory.volume ℂ‖^2) ≤ H) :
    ∀ᶠ j in l, ∀ E, ∃ b ∈ transversePhaseBox (2*Real.pi),
      let χ := constantFiniteHopShellProjection C E L b 0 rows
      let K := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks z (axialProfileMultiplier (d j) (hd j)) (axialProfileMultiplier (U j) (hU j)))
      ‖χ.comp (K.comp χ)‖ < δ := by
  let c (j : ι) := shellMatrixCoefficientMass rows (omittedShellMatrixCoeff N z (d j) (U j))
  have hp : 0 < 2*Real.pi := by positivity
  have hS (j : ι) := omittedShellMatrixCoefficientMass_hasSum N z (d j) (U j) (hd j) (hU j) rows
  have havg := eventually_exists_phase_shellCoefficientMass_lt l C hCsym ha hp hL hell c hH
    (fun j => shellMatrixCoefficientMass_nonneg rows _)
    (fun j => (hS j).summable) (fun j => (hS j).tsum_eq.trans_le (hmass j))
    (fun q => tendsto_omittedShellMatrixCoefficientMass_of_jointCoeff l N z rows d U hd hU hd₀ hU₀ q)
    (show 0 < δ^2 by positivity)
  filter_upwards [havg] with j hj
  intro E
  obtain ⟨b,hb,hblt⟩ := hj E
  refine ⟨b,hb,?_⟩
  let shell := freeTransverseShell_finite C ha hp hell E L b
  have hphys := constantZeroSlope_omittedShellMatrix_le_shellCoefficientMass C E L b N rows
    shell.toFinset z (d j) (U j) (hd j) (hU j) (fun n => shell.mem_toFinset)
  have hsmall := (ENNReal.ofReal_lt_ofReal_iff (show 0 < δ^2 by positivity)).mp (hphys.trans_lt hblt)
  exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsmall

end PeriodicAcoustic.Class39
