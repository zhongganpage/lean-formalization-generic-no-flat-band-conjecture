import PeriodicAcoustic.Class69SameComplexPhase
import PeriodicAcoustic.Class69LiouvilleExample

/-! A specific smooth elliptic physical tensor with the same prescribed
nonreal phase at every energy and two distinct marked conformal slices. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

theorem liouvilleExample_exists_fixedComplex_noFlatOn_markedVariation :
    let p := liouvilleExampleProfiles
    ∃ (c : ℝ) (hc : 0 < c)
      (hs : ContDiff ℝ ∞ ((fun x => c*p.separated.density x) ∘ torusProjection))
      (hN : (∫ x, c*p.separated.density x) = 1)
      (C : MassChartDisplacements (fun x => c*p.separated.density x)
        (cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x)) hN).coordinateMap),
      let F : Field := fun x i j => c*p.separated.field x i j
      let A := massTransportedField C.forward C.inverse F (fun x => c*p.separated.density x)
      NoFlatOn A univ ∧ (∃ a, 0 < a ∧ RealElliptic A a) ∧
      (∀ i j, ContDiff ℝ ∞ ((fun x => A x i j) ∘ torusProjection)) ∧
      (∃ hA : BoundedField A, ∀ E : ℝ,
        IsUnit (complexFormPencil A hA E (SeparatedFieldData.phase 0 sourceAxialPhase))) ∧
      ¬ ∃ G : TransversePhase → TransversePhase, MarkedPlaneMetricMap G
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x)) hN).physicalSliceMetric C F (1/2))
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x)) hN).physicalSliceMetric C F 0) := by
  obtain ⟨c,hc,hs,hN,C,hNo,hEll,hS,⟨hA,_⟩,hMarked⟩ :=
    liouvilleExample_exists_physical_noFlatOn_markedVariation
  obtain ⟨a,ha,hell⟩ := hEll
  refine ⟨c,hc,hs,hN,C,hNo,⟨a,ha,hell⟩,hS,⟨hA,fun E => ?_⟩,hMarked⟩
  exact liouvilleExampleProfiles.separated.massTransported_fixedComplex_isUnit c hc.ne' C 0 E hA ha hell
    (liouvilleExampleProfiles.sourcePencil_allEnergy_isUnit liouvilleExampleProfiles_smooth
      (fun x => (liouvilleExampleProfiles_positive x).1)
      (fun x => (liouvilleExampleProfiles_positive x).2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.2.2) E)

end PeriodicAcoustic.Class69

