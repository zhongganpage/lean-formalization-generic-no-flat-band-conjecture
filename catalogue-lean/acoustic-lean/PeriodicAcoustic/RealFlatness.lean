import PeriodicAcoustic.FixedExteriorCoercivity

/-! Presence on any open region of real phases is equivalent to a flat
energy for bounded elliptic conductivities. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- A nonempty open set of weak fibre eigenvalues at one fixed energy
forces the same eigenvalue at all real phases. -/
theorem flat_iff_open_persistence (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) :
    Flat A E ↔ ∃ U : Set Phase, IsOpen U ∧ U.Nonempty ∧ ∀ k ∈ U, Present A k E := by
  apply flat_iff_open_persistence_of_invertible_compression A hA E
  intro k
  obtain ⟨K, hK⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E k
  exact ⟨modeCube K, hK⟩

/-- If a fibre omits a prescribed energy, nearby real phases also omit it. -/
theorem isOpen_phases_omitting (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) :
    IsOpen {k : Phase | ¬ Present A k E} := by
  apply isOpen_iff_mem_nhds.mpr
  intro k hk
  obtain ⟨K, hK⟩ := exists_isUnit_fixedExteriorCompression A hA a ha hell E k
  obtain ⟨U, hkU, hU, _, f, hf, he⟩ := local_det_of_unit_high A hA E k (modeCube K) hK
  have hne : f k ≠ 0 := fun h => hk ((he k hkU).mpr h)
  filter_upwards [hU.eventually_mem hkU, (hf k hkU).continuousAt.eventually_ne hne]
    with t ht hne'
  exact fun hp => hne' ((he t ht).mp hp)

/-- Once one real phase omits an energy, such phases are open and dense. -/
theorem dense_phases_omitting (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ)
    (hk : ∃ k, ¬ Present A k E) : Dense {k : Phase | ¬ Present A k E} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  by_contra! he
  obtain ⟨k, hbad⟩ := hk
  have hUall : ∀ t ∈ U, Present A t E := by
    intro t ht
    by_contra hnt
    have hx : t ∈ U ∩ {k | ¬ Present A k E} := ⟨ht, hnt⟩
    rw [he] at hx
    exact hx
  exact hbad ((flat_iff_open_persistence A hA a ha hell E).mpr ⟨U, hU, hne, hUall⟩ k)

/-- The universal low-energy interval admits omitting phases in every
nonempty open phase region. -/
theorem low_energy_omitted_in_open (A : Field) (hA : BoundedField A) (a : ℝ)
    (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (hE : E ∈ Set.Ico 0 (4 * Real.pi^2 * a))
    (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A k E :=
  dense_iff_inter_open.mp (dense_phases_omitting A hA a ha hell E
    (low_energy_noFlatOn A a ha hA hell E hE)) U hU hne

end PeriodicAcoustic
