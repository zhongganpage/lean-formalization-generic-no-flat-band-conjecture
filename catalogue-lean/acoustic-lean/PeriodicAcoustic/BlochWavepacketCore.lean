import PeriodicAcoustic.BlochWavepacketRows
import PeriodicAcoustic.BlochWaveCharacters
import PeriodicAcoustic.WholeSpaceCutoff
import PeriodicAcoustic.BlochWeakPairing

/-! Exact inverse images of single-mode graph sections, with general
square-integrable angular amplitudes. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace

/-- Hilbert-space inverse image of the field g(q) times spatial mode n. -/
def inverseModePacket (n : Index) (g : CellL2) : WholeSpaceL2 :=
  wholeSpaceBlochEquiv.symm
    (blochScalarLift FundamentalCellL2 (periodicCellRestriction (mFourierBasis n)) g)

theorem inverseModePacket_ae (n : Index) (g : CellL2) :
    (inverseModePacket n g : Phase → ℂ) =ᵐ[volume] inverseBlochWavepacket n g := by
  let W := blochFieldGaugeEquiv.symm
    (blochScalarLift FundamentalCellL2 (periodicCellRestriction (mFourierBasis n)) g)
  let r := (vectorFourierEquiv FundamentalCellL2).symm W
  apply ae_wholeSpace_of_ae_cells _ _ (inverseBlochWavepacket_contDiff n g).continuous.measurable
  intro m
  have h₁ := wholeSpaceCellSequenceEquiv_symm_ae r m
  exact h₁.trans (inverseRow_wavepacket_ae W g n m (ungaugedModePacket_row_ae g n m))

theorem inverseBlochWavepacket_memLp (n : Index) (g : CellL2) :
    MemLp (inverseBlochWavepacket n g) 2 (volume : Measure Phase) :=
  (memLp_congr_ae (inverseModePacket_ae n g)).mp (Lp.memLp (inverseModePacket n g))

theorem periodicBloch_inverseModePacket_ae (n : Index) (g : CellL2) :
    ∀ᵐ q : Cell ∂volume, periodicWholeSpaceBlochEquiv (inverseModePacket n g) q = (g q) • mFourierBasis n := by
  let v := periodicCellRestriction (mFourierBasis n)
  filter_upwards [periodicWholeSpaceBlochEquiv_ae (inverseModePacket n g), blochScalarLift_ae FundamentalCellL2 v g]
    with q h hq
  apply periodicCellRestriction.injective
  rw [h,map_smul]
  change wholeSpaceBlochEquiv (wholeSpaceBlochEquiv.symm (blochScalarLift FundamentalCellL2 v g)) q = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hq

/-- This tuple contains the actual whole-space inverse packet followed
by its three physical momenta. -/
def inverseWavepacketGraph (n : Index) (g : CellL2) : WholeSpaceFormData :=
  fun i => i.elim (inverseModePacket n g) (fun j => inverseModePacket n (wavepacketMomentumAmplitude n j g))

theorem inverseWavepacketGraph_mem (n : Index) (g : CellL2) :
    inverseWavepacketGraph n g ∈ wholeSpaceClosedForm := by
  let f := inverseBlochWavepacket n g
  have hf := inverseBlochWavepacket_memLp n g
  have hD (j : Fin 3) : MemLp (wholeSpaceMomentumValue j f) 2 (volume : Measure Phase) := by
    rw [show wholeSpaceMomentumValue j f = _ from wholeSpaceMomentumValue_inverseBlochWavepacket n g j]
    exact inverseBlochWavepacket_memLp _ _
  have h := smooth_graph_mem_wholeSpaceClosedForm f (inverseBlochWavepacket_contDiff n g) hf hD
  have he : (fun i : BlochFormIndex => i.elim (hf.toLp f) (fun j => (hD j).toLp _)) =
      inverseWavepacketGraph n g := by
    funext i
    cases i with
    | none => exact Lp.ext (hf.coeFn_toLp.trans (inverseModePacket_ae n g).symm)
    | some j =>
      apply Lp.ext
      have h₁ := (hD j).coeFn_toLp
      change (fun y => (hD j).toLp _ y) =ᵐ[volume] fun y => inverseModePacket _ _ y
      exact h₁.trans ((wholeSpaceMomentumValue_inverseBlochWavepacket n g j).symm ▸
        (inverseModePacket_ae n (wavepacketMomentumAmplitude n j g)).symm)
  exact he ▸ h

theorem blochFormData_inverseWavepacketGraph (n : Index) (g : CellL2) :
    ∀ᵐ q : Cell ∂volume, ∀ j : BlochFormIndex, blochFormData (inverseWavepacketGraph n g) j q =
      (g q) • (phaseGraphMode (blochPhaseLift q) n).1 j := by
  filter_upwards [periodicBloch_inverseModePacket_ae n g,
    ae_all_iff.mpr (fun j => periodicBloch_inverseModePacket_ae n (wavepacketMomentumAmplitude n j g)),
    ae_all_iff.mpr (fun j => wavepacketMomentumAmplitude_ae n j g)] with q h₀ h₁ h₂
  rintro (_ | j)
  · exact h₀.trans (congrArg (fun t : CellL2 => (g q) • t)
      (phaseGraphMode_value (blochPhaseLift q) n).symm)
  · change periodicWholeSpaceBlochEquiv (inverseModePacket n (wavepacketMomentumAmplitude n j g)) q =
      g q • formGraphGrad _ j (phaseGraphMode _ n)
    rw [h₁, phaseGraphMode_grad, h₂, smul_smul, mul_comm]

/-- Every single physical Fourier graph mode, with arbitrary angular L²
amplitude, is realized by an element of the closed whole-space form domain. -/
theorem exists_wholeSpaceForm_mode_section (n : Index) (g : CellL2) :
    ∃ F ∈ wholeSpaceClosedForm, ∀ᵐ q : Cell ∂volume, ∀ j : BlochFormIndex,
      blochFormData F j q = (g q) • (phaseGraphMode (blochPhaseLift q) n).1 j :=
  ⟨inverseWavepacketGraph n g,inverseWavepacketGraph_mem n g,blochFormData_inverseWavepacketGraph n g⟩

end PeriodicAcoustic
