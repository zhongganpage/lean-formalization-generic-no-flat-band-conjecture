import PeriodicAcoustic.Class60EffectiveHighEnergy
import PeriodicAcoustic.Class59ResonantGeometry

/-! The effective directions and the constant transverse block of the
literal Class 49 tensor. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

def class49TransverseIdentity : Fin 2 → Fin 2 → ℝ :=
  (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem class49TransverseIdentity_symm (i j : Fin 2) :
    class49TransverseIdentity i j = class49TransverseIdentity j i := by
  simp only [class49TransverseIdentity, Matrix.one_apply, eq_comm (a := i) (b := j)]

theorem class49TransverseIdentity_pos (x : Fin 2 → ℝ) (hx : x ≠ 0) :
    0 < transverseBilinear class49TransverseIdentity x x := by
  have he : transverseBilinear class49TransverseIdentity x x = x 0 ^ 2 + x 1 ^ 2 := by
    norm_num [transverseBilinear, class49TransverseIdentity, Matrix.one_apply]
    ring
  rw [he]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h
      apply hx
      funext i
      fin_cases i
      · exact h0
      · exact h
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)

theorem class49_axial_pos (x : Cell) : 0 < Class49.tensor.field x 0 0 := by
  have h := Class49.elliptic x (![1, 0, 0] : Fin 3 → ℝ)
  have h' : (1/50 : ℝ) ≤ Class49.tensor.field x 0 0 := by simpa [Fin.sum_univ_succ] using h
  exact (by norm_num : 0 < (1/50 : ℝ)).trans_le h'

theorem stationaryTensor_class49_field :
    (stationaryTensor Class49.tensor class49TransverseIdentity class49TransverseIdentity_symm).field =
      Class49.tensor.field := by
  funext x i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact stationaryTensor_field_axial _ _ _ _
    · rw [stationaryTensor_field_axial_transverse, Class49.field_eq,
        ite_eq_right (Ne.symm (Fin.succ_ne_zero j))]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [stationaryTensor_field_transverse_axial, Class49.field_eq, Fin.succ_ne_zero, ite_false]
    · rw [stationaryTensor_field_transverse, Class49.field_eq]
      simp [class49TransverseIdentity, Matrix.one_apply]

private theorem class49_frequency_transverse_classification (g : Index)
    (hg : g ∈ Class49.tensor.frequencies) :
    Fin.tail g = 0 ∨ ∃ k : Fin 5, Fin.tail g = Class59.resonantShift k := by
  have h : ∀ i : Fin 9, Fin.tail (Class49.freq i) = 0 ∨
      ∃ k : Fin 5, Fin.tail (Class49.freq i) = Class59.resonantShift k := by
    decide +kernel
  change g ∈ Class49.frequencies at hg
  unfold Class49.frequencies at hg
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
  exact h i

theorem class49_effective_transverse_direction (q : TransverseLattice) (hq : q ≠ 0)
    (he : EffectiveTransverseShift Class49.tensor q) :
    ∃ k : Fin 5, q = Class59.resonantShift k ∨ q = -Class59.resonantShift k := by
  obtain ⟨g, rfl, hg⟩ := he
  have hg' : g ∈ stationaryShifts Class49.tensor := by
    by_contra! h
    exact hg (stationaryCoefficient_eq_zero_outside _ _ h)
  rw [stationaryShifts, Finset.mem_insert, Finset.mem_union] at hg'
  rcases hg' with rfl | h | h
  · exact (hq rfl).elim
  · rcases class49_frequency_transverse_classification g h with h₀ | ⟨k, hk⟩
    · exact (hq h₀).elim
    · exact ⟨k, Or.inl hk⟩
  · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    change -Fin.tail r ≠ 0 at hq
    rcases class49_frequency_transverse_classification r hr with h₀ | ⟨k, hk⟩
    · exact (hq (by rw [h₀, neg_zero])).elim
    · exact ⟨k, Or.inr (congrArg Neg.neg hk)⟩

theorem class49_resonantShift_ne_zero (k : Fin 5) : Class59.resonantShift k ≠ 0 := by
  have h : ∀ k : Fin 5, Class59.resonantShift k ≠ 0 := by decide +kernel
  exact h k

theorem class49_vertical_effective : EffectiveTransverseShift Class49.tensor (Class59.resonantShift 4) := by
  refine ⟨Class49.freq 8, by decide +kernel, ?_⟩
  rw [Class49.coefficient_stored]
  intro hz
  have h := congrArg Complex.re hz
  norm_num [Class49.weight] at h
  change (98 : ℝ) = 0 at h
  norm_num at h

end PeriodicAcoustic.Class60
