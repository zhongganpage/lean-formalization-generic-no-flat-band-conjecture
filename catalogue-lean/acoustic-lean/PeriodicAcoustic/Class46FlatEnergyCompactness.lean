import PeriodicAcoustic.WeakFibre

/-! Uniform ellipticity and a common high-energy omission threshold
confine all flat energies to a compact positive interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace PeriodicAcoustic.Class46

/-- The lower endpoint of the common flat-energy interval follows from
the physical low-energy exclusion at the same ellipticity floor. -/
theorem flatEnergy_mem_commonInterval
    (A : Field) (hA : BoundedField A) {a : ℝ} (ha : 0 < a)
    (hell : RealElliptic A a) {T E : ℝ} (hHigh : NoFlatOn A (Ioi T)) (hFlat : Flat A E) :
    E ∈ Icc (4*Real.pi^2*a) T := by
  have hE₀ : 0 ≤ E := present_nonneg ha.le hA hell (hFlat 0)
  constructor
  · apply le_of_not_gt
    intro hE
    obtain ⟨k,hk⟩ := low_energy_noFlatOn A a ha hA hell E ⟨hE₀,hE⟩
    exact hk (hFlat k)
  · apply le_of_not_gt
    intro hE
    obtain ⟨k,hk⟩ := hHigh E hE
    exact hk (hFlat k)

/-- Every sequence of full flat energies for fibres with a common
positive floor and a common high-energy cutoff has a subsequential
limit in the same strictly positive bounded window. -/
theorem exists_flatEnergy_tendsto_subseq
    (A : ℕ → Field) (hA : ∀ j, BoundedField (A j)) {a : ℝ} (ha : 0 < a)
    (hell : ∀ j, RealElliptic (A j) a) {T : ℝ}
    (hHigh : ∀ j, NoFlatOn (A j) (Ioi T))
    (E : ℕ → ℝ) (hFlat : ∀ j, Flat (A j) (E j)) :
    ∃ E₀ ∈ Icc (4*Real.pi^2*a) T, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (E ∘ σ) atTop (𝓝 E₀) :=
  isCompact_Icc.tendsto_subseq (fun j =>
    flatEnergy_mem_commonInterval (A j) (hA j) ha (hell j) (hHigh j) (hFlat j))

end PeriodicAcoustic.Class46
