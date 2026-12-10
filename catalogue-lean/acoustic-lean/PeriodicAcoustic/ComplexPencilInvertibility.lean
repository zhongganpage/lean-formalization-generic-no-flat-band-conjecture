import PeriodicAcoustic.PencilInvertibility
import PeriodicAcoustic.ComplexPhysicalPersistence

/-! At a fixed complex phase, exclusion of nonzero weak solutions is
equivalent to bounded invertibility of the graph pencil. -/

open scoped BigOperators

namespace PeriodicAcoustic

/-- An omitting complex fibre of a bounded elliptic field is genuinely
invertible in the graph realization. -/
theorem isUnit_complexFormPencil_iff_omitted (A : Field) (hA : BoundedField A)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (z : Fin 3 → ℂ) :
    IsUnit (complexFormPencil A hA E z) ↔ ¬ ComplexPresent A hA E z := by
  let P := complexFormPencil A hA E z
  have hiff : (¬ ComplexPresent A hA E z) ↔ Function.Injective P := by
    change (¬ ∃ u, u ≠ 0 ∧ P u = 0) ↔ Function.Injective P.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact ⟨fun h u hu => by_contradiction fun hn => h ⟨u,hn,hu⟩,
      fun h ⟨u,hu,hz⟩ => hu (h u hz)⟩
  constructor
  · intro h
    exact hiff.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
  · intro h
    let R := ∑ i, ‖z i‖
    obtain ⟨N,hN⟩ := exists_uniform_isUnit_complexExteriorCompression A hA a ha hell E R
    have hzi (i : Fin 3) : ‖z i‖ ≤ R := Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ i)
    exact isUnit_graphPencil_of_injective P (modeCube N) (hN z hzi E le_rfl) (hiff.mp h)

end PeriodicAcoustic
