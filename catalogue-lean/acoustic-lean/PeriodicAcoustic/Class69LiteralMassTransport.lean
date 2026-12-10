import PeriodicAcoustic.Class69CellMassChart
import PeriodicAcoustic.Class69MassTransportExclusion

/-! All-energy omission for the literal physical pushforward by the
successive conditional mass primitives. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

namespace SeparatedFieldData

variable {ι η : Type*} [Fintype ι] [Nonempty ι] (d : SeparatedFieldData ι)

/-- At each energy the complete common transverse eigenfamily may depend
on the energy. The same explicitly determined triangular change of
variables carries the result to all unweighted real weak fibres. -/
theorem exists_triangularMassTransport_noFlatOn
    (hρ : ContDiff ℝ ∞ (d.density ∘ torusProjection))
    (hpos : ∀ x, 0 < d.density x) (hnormal : (∫ x, d.density x) = 1)
    (β : TransversePhase) (hm : ∀ y, 0 < d.transverseMass y)
    (ha : ∀ t, 0 < d.axialConductivity t) (hb : ∀ j t, 0 < d.transverseTime j t)
    (hC : ∀ j y (v : Fin 2 → ℝ), v ≠ 0 →
      0 < ∑ i, ∑ l, d.transverseTensor j i l y*(v i*v l))
    (ψ : ℝ → η → TransverseFormVector β) (eig : ℝ → η → ι → ℝ)
    (heig : ∀ E i, d.IsCommonWeakEigenmode β E (ψ E i) (eig E i))
    (hComplete : ∀ E (f : TransverseL2),
      (∀ i, transverseWeightedPair d.transverseMass (ψ E i).val f = 0) → f = 0) :
    ∃ C : MassChartDisplacements d.density
      (cellTriangularMassChart d.density hρ hpos hnormal).coordinateMap,
      NoFlatOn (massTransportedField C.forward C.inverse d.field d.density) univ := by
  obtain ⟨C⟩ := cellTriangularMassChart_exists_displacements d.density hρ hpos hnormal
  exact ⟨C,d.massTransportedField_noFlatOn C.forward C.inverse C.smooth_forward C.smooth_inverse
    C.left C.right C.jacobian_eq β hm ha hb hC ψ eig heig hComplete⟩

end SeparatedFieldData

end PeriodicAcoustic.Class69

