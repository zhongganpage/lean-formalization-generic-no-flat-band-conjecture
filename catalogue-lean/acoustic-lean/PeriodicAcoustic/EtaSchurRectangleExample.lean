import PeriodicAcoustic.EtaSchurRectangleSoundness

/-! A one-mode Schur test with nonzero residuals on the literal unmatched
family. The transverse antiperiodic phase couples the retained zero mode
to its axial neighbours. -/

open Matrix

namespace PeriodicAcoustic.Inertia.R159.EtaSchurRectangleExample

open RationalTrigTensor EtaSchurRectangleData

def retained : Finset Index := {0}

private def diagonalWitness (bound pivot : ℚ) : GaussianGramWitness retained :=
  ⟨bound, ⟨1, 1, fun _ => pivot⟩⟩

private def residualWitness : GaussianGramWitness retained :=
  diagonalWitness (1/5) (1/25 - 2*(1/80)^2/(21/1000))

/-- Keep the zero mode and use zero corrections at normalized phase
`(0,1/2,0)`. The parameter interval is `[-1/10,1/10]`, and the normalized
energy interval is `[0,1/250]`. -/
def accepted : EtaSchurRectangleData where
  box := ⟨-1/10, 1/10, 0, 1/250, fun j => if j = 1 then 1/2 else 0⟩
  floor := 1/50
  cap := 1/250
  retained := retained
  exterior := ∅
  trial := ⟨0, 0⟩
  witness := ⟨1, 1/2, fun _ => residualWitness, fun _ => residualWitness,
    diagonalWitness (31/125) 0, fun _ => diagonalWitness (1/500) 0⟩

/-- Relax only the effective-deviation bound. The four updated witnesses
pass, but the new bound leaves only equality in the margin test. -/
def rejected : EtaSchurRectangleData :=
  {accepted with witness :=
    {accepted.witness with deviation := fun _ => diagonalWitness (26/125) ((26/125)^2-(1/500)^2)}}

set_option maxRecDepth 16000 in
theorem accepted_axial_coupling :
    (etaRationalTensor (1/10)).pencilEntry accepted.q 0 (Class49.g 1 0 0) 0 =
      QuadraticAlgebra.C (1/80 : ℚ) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem accepted_check : accepted.check = true := by decide +kernel

theorem accepted_valid : accepted.box.Valid :=
  accepted.valid_of_check accepted_check

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem rejected_deviation_passes (i : Fin 4) : rejected.deviationPass i = true := by
  fin_cases i <;> decide +kernel

theorem rejected_checks_except_margin :
    rejected.BoundsValid ∧ rejected.floorPass = true ∧ rejected.midpointPass = true ∧
      ∀ i, rejected.leftPass i = true ∧ rejected.rightPass i = true ∧ rejected.deviationPass i = true := by
  obtain ⟨hb,hf,hm,hc,_⟩ := accepted.check_iff.mp accepted_check
  exact ⟨hb,hf,hm,fun i => ⟨(hc i).1,(hc i).2.1,rejected_deviation_passes i⟩⟩

theorem rejected_check : rejected.check = false := by
  have hmargin : ¬ rejected.HasMargin := by decide +kernel
  exact Bool.eq_false_iff.mpr fun h => hmargin ((rejected.check_iff.mp h).2.2.2.2)

end PeriodicAcoustic.Inertia.R159.EtaSchurRectangleExample
