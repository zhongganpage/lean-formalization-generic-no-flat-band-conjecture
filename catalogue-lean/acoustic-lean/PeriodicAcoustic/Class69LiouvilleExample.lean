import PeriodicAcoustic.Class69LiouvilleAllEnergy
import PeriodicAcoustic.Class69LiouvilleExampleProfiles
import PeriodicAcoustic.Class69PhysicalComplexPhase

/-! A specific smooth uniformly elliptic unweighted coefficient with
all-energy complex-fibre invertibility and different marked slices. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The exact positive cosine profiles give one physical all-energy
example with varying marked conformal class. -/
theorem liouvilleExample_exists_physical_noFlatOn_markedVariation :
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
      (∃ hA : BoundedField A, ∀ E : ℝ, ∃ (k : Phase) (t : ℝ), 0 < t ∧
        IsUnit (complexFormPencil A hA E (complexAxialPerturbation k t))) ∧
      ¬ ∃ G : TransversePhase → TransversePhase, MarkedPlaneMetricMap G
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x)) hN).physicalSliceMetric C F (1/2))
        ((cellTriangularMassChart (fun x => c*p.separated.density x) hs
          (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x)) hN).physicalSliceMetric C F 0) := by
  obtain ⟨c,hc,hs,hN,C,hNoFlat,hEll,hSmooth,hMarked⟩ :=
    liouvilleExampleProfiles.exists_normalized_massTransport_noFlatOn_markedVariation
      liouvilleExampleProfiles_smooth liouvilleExampleProfiles_density_positive
      (fun x => (liouvilleExampleProfiles_positive x).1)
      (fun x => (liouvilleExampleProfiles_positive x).2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.2.1)
      (fun x => (liouvilleExampleProfiles_positive x).2.2.2.2.2)
      (1/2) 0 liouvilleExampleProfiles_marked_ratio
  refine ⟨c,hc,hs,hN,C,hNoFlat,hEll,hSmooth,?_,hMarked⟩
  obtain ⟨a,ha,hell⟩ := hEll
  have hEntries := massTransportedField_continuous C.forward C.inverse C.smooth_forward C.smooth_inverse
    (fun x i j => c*liouvilleExampleProfiles.separated.field x i j)
    (fun i j => continuous_const.mul (liouvilleExampleProfiles.separated.field_continuous i j))
    (fun x => c*liouvilleExampleProfiles.separated.density x)
    (continuous_const.mul liouvilleExampleProfiles.separated.density_continuous)
    (fun x => mul_pos hc (liouvilleExampleProfiles_density_positive x))
  exact ⟨continuous_boundedField hEntries,
    exists_complexAxial_isUnit_of_noFlatOn _ _ ha hell hNoFlat⟩

end PeriodicAcoustic.Class69

