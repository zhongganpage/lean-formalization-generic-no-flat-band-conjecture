import PeriodicAcoustic.Class66Class49MatchedHighEnergy
import PeriodicAcoustic.Class66NearReference

/-! The matched all-energy neighborhood at the literal Class 49
coefficient, conditional only on the original all-energy reference test. -/

noncomputable section

open UnitAddTorus Set

namespace PeriodicAcoustic.Class66

open Class60

theorem exists_class49Matched_noFlatOn_univ
    (hReference : NoFlatOn Class49.tensor.field univ) :
    ∃ d₀ > 0, ∃ γ₀ > 0,
      ∀ (α : Cell → ℝ), SmoothPeriodicScalar (fun x => (α x : ℂ)) →
        MatchedProfileCloseness d₀ (α-(fun x => Class49.tensor.field x 0 0)) →
        ∀ γ ∈ Icc 0 γ₀, NoFlatOn (matchedField α class49TransverseIdentity γ) univ := by
  have heq : (fun x => class49AxialReference.field x 0 0) =
    (fun x => Class49.tensor.field x 0 0) := funext (axialEffectiveTensor_field_axial Class49.tensor)
  have hell : RealElliptic (matchedField (fun x => class49AxialReference.field x 0 0)
      class49TransverseIdentity 0) (1/50) := by
    rw [matchedField_class49_zero_eq]
    exact Class49.elliptic
  have hFlat : NoFlatOn (matchedField (fun x => class49AxialReference.field x 0 0)
      class49TransverseIdentity 0) univ := by
    rw [matchedField_class49_zero_eq]
    exact hReference
  obtain ⟨d₀,hd₀,γ₀,hγ₀,hAll⟩ := exists_matchedField_noFlatOn_univ_of_near_line_reference
    class49AxialReference class49TransverseIdentity class49TransverseIdentity_symm class49TransverseIdentity_pos
    (1/2) Class59.theta (1/50) (1/2) (1/25) (by norm_num [Class59.theta]) (by norm_num)
    (by norm_num) (by norm_num) class49AxialReference_smooth class49AxialReference_axial_floor
    class49_halfPhase_momentum_floor hell hFlat class49AxialReference_line_lower
    (fun h => (class49AxialReference_has_nonzero_shift h).elim)
  refine ⟨d₀,hd₀,γ₀,hγ₀,fun α hs hDiff γ hγ => hAll α hs ?_ γ hγ⟩
  rw [heq]
  exact hDiff

end PeriodicAcoustic.Class66
