import FlatBands.Genericity.Genericity
import FlatBands.Genericity.SmoothFields

open Set

namespace FlatBands.TorusFibre

variable {n : ℕ}

/-- The elliptic cone with the topology of uniform convergence of all derivatives
through order `m` on the periodic cell. -/
abbrev EllipticSmoothFields (n : ℕ) (m : WithTop ℕ∞) (V : RealPotential n) :=
  {A : SmoothField n m // (0 : ℝ) ∈ identityAdmissible (ofField V A.field)}

/-- Generic absence of flat bands in the C^m coefficient topology. -/
theorem generic_noFlat_Cm (j : Fin n) (m : WithTop ℕ∞) (V : RealPotential n) :
    Dense (physicalNoFlat j V (fun x : EllipticSmoothFields n m V => x.val.field)) ∧
    IsGδ (physicalNoFlat j V (fun x : EllipticSmoothFields n m V => x.val.field)) := by
  apply generic_noFlat_of_field_lines j V (fun x : EllipticSmoothFields n m V => x.val.field)
    (SmoothField.continuous_field.comp continuous_subtype_val)
    (fun x => x.property) (S := Set.univ) dense_univ
  intro x _
  let line : ℝ → EllipticSmoothFields n m V := fun s =>
    ⟨x.val.shift (max s 0), by
      rw [SmoothField.field_shift]
      exact (identityAdmissible_shiftField V x.val.field (max s 0)).2
        (identityAdmissible_isUpperSet _ (le_max_right s 0) x.property)⟩
  have hline : Continuous line :=
    ((SmoothField.continuous_shift x.val).comp (continuous_id.max continuous_const)).subtype_mk _
  refine ⟨line, 1, ?_, hline.continuousAt, zero_lt_one, ?_⟩
  · apply Subtype.ext
    simp [line]
  · intro s hs
    change (x.val.shift (max s 0)).field = _
    rw [max_eq_left hs.1.le, SmoothField.field_shift]

end FlatBands.TorusFibre
