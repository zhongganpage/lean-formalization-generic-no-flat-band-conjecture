import PeriodicAcoustic.Class44LayeredShellHopAverage
import PeriodicAcoustic.Class44PhysicalShellBlockSum
import PeriodicAcoustic.Class44RowFourierSmooth
import PeriodicAcoustic.Class44PhaseBoxAverage

/-! A measurable Fourier bound for a physical compressed transverse row. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal Topology

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class41 Class43

/-- The square of the actual compressed row norm has a measurable
majorant whose phase integral is bounded by the decaying Fourier budget.
The same weight works for all rows, energies, and admissible paddings. -/
theorem exists_layeredPhysicalRow_averageMajorant
    (F B : UnitAddCircle → ℝ) (hF : Continuous F) (hB : Continuous B)
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {Bmin Bmax Flo Fhi L a : ℝ} (hFlo : 0 < Flo) (hFbounds : ∀ z, Flo ≤ F z ∧ F z ≤ Fhi)
    (hBmin : 0 < Bmin) (hBbounds : ∀ z, Bmin ≤ B z ∧ B z ≤ Bmax)
    (hL : 0 ≤ L) (ha : 0 < a)
    (hG : ∀ i j, Continuous (fun y => layeredTransverseMatrix B 0 F y i j))
    (hGsym : ∀ y i j, layeredTransverseMatrix B 0 F y i j = layeredTransverseMatrix B 0 F y j i)
    (hG₀ : ∀ y (z : TransversePhase), 0 ≤ ∑ i, ∑ j, layeredTransverseMatrix B 0 F y i j*(z i*z j)) :
    ∃ w : ℤ → ℝ, (∀ n, 0 ≤ w n) ∧ (∃ C, ∀ n, w n ≤ C) ∧ Tendsto w cofinite (𝓝 0) ∧
      ∀ E ≥ 0, ∀ (d : ℝ), 0 ≤ d → ∀ (hell : RealElliptic
        (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) a),
      E+L < d*(2*Real.pi)^2 →
      ∀ (e : C(UnitAddCircle × UnitAddCircle, ℂ)) (_he : SmoothPeriodicScalar (rowTransverseSymbol e)),
      ∀ (cap : ℤ → ℝ), (∀ n, 0 ≤ cap n) →
      (∀ n x, ‖rowLastSymbol (rowFourierCoefficient e n) x‖ ≤ cap n) →
      (∀ n x, ‖scalarMomentum 2 (rowLastSymbol (rowFourierCoefficient e n)) x‖ ≤ cap n) →
      let p := 2*Real.pi
      let S (b : ℝ × ℝ) := paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
        hG hGsym d ha hell ![b.1,b.2] 0 E L 0
      let U := continuousScalarL2Mul (rowTransverseSymbol e)
      ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
        (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p,
          ENNReal.ofReal (‖(S b).starProjection.comp (U.comp (S b).starProjection)‖^2) ≤ f b) ∧
        (∫⁻ b, f b ∂phaseSquareMeasure p) ≤ ∑' n, ENNReal.ofReal (w n*(cap n)^2) := by
  obtain ⟨w,hw₀,hwBound,hw,hHop⟩ := exists_layeredPhysicalShellHop_weight F B hF hB hFs hBs
    hFlo hFbounds hBmin hBbounds hL ha hG hGsym hG₀
  refine ⟨w,hw₀,hwBound,hw,?_⟩
  intro E hE d hd hell hPad e he cap hcap h₀ h₁
  let p := 2*Real.pi
  let G := layeredTransverseMatrix B 0 F
  let A := stationaryField (fun _ => d) G 0
  let hA := continuous_boundedField (stationaryField_continuous (fun _ => d) G 0 continuous_const hG)
  let hs := stationaryField_symmetric (fun _ => d) G 0 hGsym
  let P (b : ℝ × ℝ) (m : ℤ) := physicalChannelShell A hA a ha hell hs
    (linkedPhase ![b.1,b.2] 0 0) (E-L) (E+L) m
  let Q (n : ℤ) := continuousScalarL2Mul (rowLastSymbol (rowFourierCoefficient e n))
  let H (n : ℤ) (b : ℝ × ℝ) :=
    ∑' m : ℤ, ENNReal.ofReal
      (shellHilbertSchmidtSq (P b m) (P b (m+n)) ((Q n).comp (characterL2Mul (firstChannelCharacter n))))
  have hMajor (n : ℤ) :
      ∃ f : ℝ × ℝ → ℝ≥0∞, Measurable f ∧
        (∀ b ∈ Ioc 0 p ×ˢ Ioc 0 p, H n b ≤ f b) ∧
        (∫⁻ b, f b ∂phaseSquareMeasure p) ≤ ENNReal.ofReal (w n*(cap n)^2) := by
    let eₙ := rowLastSymbol (rowFourierCoefficient e n)
    have heₙ : SmoothPeriodicScalar eₙ := rowLastSymbol_fourierCoefficient_smooth e he n
    have hInv (i : Fin 3) (hi : i ≠ 2) (x : Cell) (t : ℝ) :
        eₙ (x+coordinateShift i t) = eₙ x := by
      have hxy : (x+coordinateShift i t) 2 = x 2 := by
        simp [coordinateShift, Pi.single_eq_of_ne hi.symm]
      exact congrArg (rowFourierCoefficient e n) hxy
    exact hHop n E hE d hd hell hPad eₙ heₙ hInv (cap n) (hcap n) (h₀ n) (h₁ n)
  choose f hf hPoint hAvg using hMajor
  refine ⟨fun b => ∑' n, f n b, Measurable.tsum hf, ?_, ?_⟩
  · intro b hb
    have hRow := paddedLayeredShell_rowCompression_sq_le_fourierSum B F d hd hG hGsym hG₀
      ha hell ![b.1,b.2] ![b.1,b.2] hPad e
    have hshift : shiftedTransversePhase (![b.1,b.2] : TransversePhase) 0 0 = ![b.1,b.2] := by
      funext i
      simp [shiftedTransversePhase]
    let T (z : TransversePhase) (m : ℤ) := physicalChannelShell A hA a ha hell hs
      (linkedPhase z 0 0) (E-L) (E+L) m
    let H' (z : TransversePhase) (n : ℤ) := ∑' m : ℤ, ENNReal.ofReal
      (shellHilbertSchmidtSq (T z m) (T z (m+n)) ((Q n).comp (characterL2Mul (firstChannelCharacter n))))
    have hEq : (∑' n, H' (shiftedTransversePhase ![b.1,b.2] 0 0) n) = ∑' n, H n b :=
      congrArg (fun z => ∑' n, H' z n) hshift
    exact hRow.trans (hEq.le.trans (ENNReal.tsum_le_tsum (fun n => hPoint n b hb)))
  · rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    exact ENNReal.tsum_le_tsum hAvg

end PeriodicAcoustic.Class44
