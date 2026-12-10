import PeriodicAcoustic.JointFibreDeterminant
import PeriodicAcoustic.AnalyticPhaseNull
import PeriodicAcoustic.BlochPhaseMeasure

/-! Almost every fibre avoids every energy of a prescribed null set of
nonflat levels, with no eigenbranch enumeration. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Outside the flat levels, a Lebesgue-null energy set is incident to
only a null set of real phases. -/
theorem volume_null_phase_incidence_outside_flat (A : Field) (hA : BoundedField A) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (N : Set ℝ) (hN : volume N = 0) :
    (volume : Measure Phase) {k | ∃ E ∈ N, Present A k E ∧ ¬ Flat A E} = 0 := by
  let S : Set (Phase × ℝ) := {p | Present A p.1 p.2 ∧ ¬ Flat A p.2}
  apply volume_phaseProjection_null_of_local_analytic_directions S _ N hN
  intro p hp
  obtain ⟨U, hU, hpU, D, hD, htest⟩ := exists_local_joint_fibre_determinant A hA ha hell p
  obtain ⟨d, _, hd⟩ := fibreDeterminant_nonzero_direction A hA ha hell (hU.mem_nhds hpU) htest hp.1
    (not_forall.mp hp.2)
  refine ⟨D,d,hD p hpU,?_ ,hd⟩
  filter_upwards [hU.mem_nhds hpU] with q hq hS
  exact (htest q hq).mp hS.1

/-- The normalized Bloch torus has the same null-incidence conclusion. -/
theorem ae_bloch_omits_null_nonflat_levels (A : Field) (hA : BoundedField A) {a : ℝ}
    (ha : 0 < a) (hell : RealElliptic A a) (N : Set ℝ) (hN : volume N = 0) :
    ∀ᵐ q : Cell ∂volume, ∀ E ∈ N, ¬ Flat A E → ¬ Present A (blochPhaseLift q) E := by
  have h : ∀ᵐ k : Phase ∂volume, ¬ (∃ E ∈ N, Present A k E ∧ ¬ Flat A E) := by
    rw [ae_iff]
    simpa only [not_not] using volume_null_phase_incidence_outside_flat A hA ha hell N hN
  exact (blochPhaseLift_quasiMeasurePreserving.ae h).mono (fun q hq E he hflat hp => hq ⟨E,he,hp,hflat⟩)

end PeriodicAcoustic
