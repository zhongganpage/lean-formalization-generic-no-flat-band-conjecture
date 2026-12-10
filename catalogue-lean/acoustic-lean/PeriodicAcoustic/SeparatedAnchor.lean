import PeriodicAcoustic.PhysicalNullEnergy
import PeriodicAcoustic.FiniteFibreEnergies
import PeriodicAcoustic.GenericAnchor

/-! A nonflat reference gives spectrally disjoint real fibres. -/

noncomputable section

open Set Filter MeasureTheory

namespace PeriodicAcoustic

/-- Almost every phase has spectrum disjoint from that of the given
reference phase whenever the tensor has no flat energy. -/
theorem ae_separatedFibres_of_noFlat (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hflat : NoFlatOn A univ) (k₀ : Phase) :
    ∀ᵐ k : Phase ∂volume, SeparatedFibres A k₀ k := by
  let N : Set ℝ := {E | Present A k₀ E}
  have hN : volume N = 0 := (countable_weak_energies A hA hs a ha hell k₀).measure_zero _
  have hn := volume_null_phase_incidence_outside_flat A hA ha hell N hN
  rw [ae_iff]
  apply measure_mono_null _ hn
  intro k hk
  obtain ⟨E, hE⟩ := not_forall.mp hk
  have hp : Present A k₀ E ∧ Present A k E := not_not.mp hE
  obtain ⟨q, hq⟩ := hflat E (mem_univ _)
  exact ⟨E, hp.1, hp.2, fun h => hq (h q)⟩

/-- The second fibre can be chosen in any nonempty open set of phases. -/
theorem exists_separatedFibres_in_open_of_noFlat (A : Field) (hA : BoundedField A)
    (hs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (hflat : NoFlatOn A univ) (k₀ : Phase) (U : Set Phase) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ k ∈ U, SeparatedFibres A k₀ k := by
  have h := ae_separatedFibres_of_noFlat A hA hs ha hell hflat k₀
  have hUpos : 0 < (volume : Measure Phase) U := hU.measure_pos _ hne
  have : NeBot (ae ((volume : Measure Phase).restrict U)) := ae_restrict_neBot.mpr hUpos.ne'
  exact ((ae_restrict_mem hU.measurableSet).and (ae_restrict_of_ae h)).exists

end PeriodicAcoustic
