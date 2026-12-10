import PeriodicAcoustic.Class60GraphLineTests

/-! Removing redundant stored transverse frequencies preserves the
physical axial coefficient and the full signed graph tests. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ComplexConjugate Classical

namespace PeriodicAcoustic.Class60

def EffectiveTransverseShift (A : TrigTensor) (q : TransverseLattice) : Prop :=
  ∃ g : Index, Fin.tail g = q ∧ A.coefficient g 0 0 ≠ 0

theorem effectiveTransverseShift_neg (A : TrigTensor) (q : TransverseLattice) :
    EffectiveTransverseShift A (-q) ↔ EffectiveTransverseShift A q := by
  have h (g : TransverseLattice) :
      EffectiveTransverseShift A g → EffectiveTransverseShift A (-g) := by
    rintro ⟨s, hs, hs₀⟩
    refine ⟨-s, ?_, ?_⟩
    · change -Fin.tail s = -g
      rw [hs]
    · rw [A.coefficient_neg]
      intro hz
      apply hs₀
      simpa only [Complex.conj_conj, map_zero] using congrArg (starRingEnd ℂ) hz
  exact ⟨fun hg => by simpa only [neg_neg] using h (-q) hg, h q⟩

def axialEffectiveTensor (A : TrigTensor) : TrigTensor := by
  classical
  exact stationaryFilteredTensor A (fun q => q = 0 ∨ EffectiveTransverseShift A q)

private theorem effectiveAxialPredicate_neg (A : TrigTensor) (q : TransverseLattice) :
    (-q = 0 ∨ EffectiveTransverseShift A (-q)) ↔ (q = 0 ∨ EffectiveTransverseShift A q) := by
  rw [neg_eq_zero, effectiveTransverseShift_neg]

theorem axialEffectiveTensor_coefficient (A : TrigTensor) (g : Index) :
    (axialEffectiveTensor A).coefficient g 0 0 = A.coefficient g 0 0 := by
  classical
  have h := stationaryFilteredTensor_coefficient A (fun q => q = 0 ∨ EffectiveTransverseShift A q)
    (Or.inl rfl) (effectiveAxialPredicate_neg A) g 0 0
  rw [axialEffectiveTensor, h]
  split
  · rfl
  · rename_i hg
    exact (by_contra fun hne => hg (Or.inr ⟨g, rfl, hne⟩)).symm

theorem stationaryFilteredTensor_shifts (A : TrigTensor) (P : TransverseLattice → Prop)
    [DecidablePred P] (h0 : P 0) (hneg : ∀ q, P (-q) ↔ P q) :
    stationaryShifts (stationaryFilteredTensor A P) =
      (stationaryShifts A).filter (fun g => P (Fin.tail g)) := by
  classical
  ext g
  simp only [stationaryShifts, stationaryFilteredTensor, Finset.mem_insert, Finset.mem_union,
    Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hg, hp⟩ | ⟨q, ⟨hq, hp⟩, rfl⟩)
    · exact ⟨Or.inl rfl, h0⟩
    · exact ⟨Or.inr (Or.inl hg), hp⟩
    · exact ⟨Or.inr (Or.inr ⟨q, hq, rfl⟩), (hneg (Fin.tail q)).mpr hp⟩
  · rintro ⟨rfl | hg | ⟨q, hq, rfl⟩, hp⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hg, hp⟩)
    · exact Or.inr (Or.inr ⟨q, ⟨hq, (hneg (Fin.tail q)).mp hp⟩, rfl⟩)

theorem axialEffectiveTensor_shifts (A : TrigTensor) :
    stationaryShifts (axialEffectiveTensor A) =
      (stationaryShifts A).filter (fun g => Fin.tail g = 0 ∨ EffectiveTransverseShift A (Fin.tail g)) := by
  classical
  exact stationaryFilteredTensor_shifts A (fun q => q = 0 ∨ EffectiveTransverseShift A q)
    (Or.inl rfl) (effectiveAxialPredicate_neg A)

private theorem stationaryLineAverage_shifts (A : TrigTensor) (q : TransverseLattice) :
    stationaryShifts (stationaryLineAverage A q) =
      (stationaryShifts A).filter (fun g => transverseDet q (Fin.tail g) = 0) := by
  apply stationaryFilteredTensor_shifts
  · simp [transverseDet]
  · intro r
    have h : transverseDet q (-r) = -transverseDet q r := by
      simp only [transverseDet, Pi.neg_apply]
      ring
    rw [h, neg_eq_zero]

private theorem stationaryAxialField_eq_sum (A : TrigTensor) (x : Cell) :
    (A.field x 0 0 : ℂ) = ∑ g ∈ stationaryShifts A, A.coefficient g 0 0 * mFourier g x := by
  classical
  have h := A.field_mul_mode 0 0 0 x
  simp only [mFourier_zero, ContinuousMap.one_apply, mul_one, add_zero] at h
  let S := stationaryShifts A
  have hz : (0 : Index) ∈ S := Finset.mem_insert_self _ _
  have hp (g : Index) (hg : g ∈ A.frequencies) : g ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hg)
  have hm (g : Index) (hg : g ∈ A.frequencies) : -g ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
  rw [h]
  change _ = ∑ g ∈ S, A.coefficient g 0 0 * mFourier g x
  simp only [TrigTensor.coefficient, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul]
  rw [Finset.sum_comm (s := S) (t := A.frequencies), Finset.sum_comm (s := S) (t := A.frequencies)]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, ite_eq_left hz, mFourier_zero,
    ContinuousMap.one_apply, mul_one, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun g hg => by simp only [hp g hg, hm g hg, ite_true]

theorem axialEffectiveTensor_field_axial (A : TrigTensor) (x : Cell) :
    (axialEffectiveTensor A).field x 0 0 = A.field x 0 0 := by
  apply Complex.ofReal_injective
  rw [stationaryAxialField_eq_sum, stationaryAxialField_eq_sum]
  simp only [axialEffectiveTensor_coefficient]
  apply Finset.sum_subset (by rw [axialEffectiveTensor_shifts]; exact Finset.filter_subset _ _)
  intro g hg hgb
  rw [axialEffectiveTensor_shifts] at hgb
  have hc : A.coefficient g 0 0 = 0 := by
    by_contra hne
    exact hgb (Finset.mem_filter.mpr ⟨hg, Or.inr ⟨g, rfl, hne⟩⟩)
  rw [hc, zero_mul]

theorem stationaryTensor_axialEffective_field (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) :
    (stationaryTensor (axialEffectiveTensor A) C hC).field = (stationaryTensor A C hC).field := by
  funext x i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [stationaryTensor_field_axial, axialEffectiveTensor_field_axial]
    · simp only [stationaryTensor_field_axial_transverse]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [stationaryTensor_field_transverse_axial]
    · simp only [stationaryTensor_field_transverse]

private theorem stationarySignedFourierForm_eq_of_axial_coeff_subset {A B : TrigTensor}
    (hcoeff : ∀ g, B.coefficient g 0 0 = A.coefficient g 0 0)
    (hsub : stationaryShifts B ⊆ stationaryShifts A) (a θ : ℝ) (f : Index → ℂ) :
    stationarySignedFourierForm B a θ f = stationarySignedFourierForm A a θ f := by
  unfold stationarySignedFourierForm
  simp only [stationarySignedFourierEntry, hcoeff]
  apply Finset.sum_subset hsub
  intro g _ hg
  have h : A.coefficient g 0 0 = 0 :=
    (hcoeff g).symm.trans (stationaryCoefficient_eq_zero_outside B g hg)
  simp only [sub_sub_cancel, h, mul_zero, zero_mul, Complex.zero_re, tsum_zero]

theorem stationarySignedFourierForm_axialEffective (A : TrigTensor) (a θ : ℝ) (f : Index → ℂ) :
    stationarySignedFourierForm (axialEffectiveTensor A) a θ f = stationarySignedFourierForm A a θ f :=
  stationarySignedFourierForm_eq_of_axial_coeff_subset (axialEffectiveTensor_coefficient A)
    (by rw [axialEffectiveTensor_shifts]; exact Finset.filter_subset _ _) a θ f

theorem stationarySignedFourierForm_line_axialEffective (A : TrigTensor) (q : TransverseLattice)
    (a θ : ℝ) (f : Index → ℂ) :
    stationarySignedFourierForm (stationaryLineAverage (axialEffectiveTensor A) q) a θ f =
      stationarySignedFourierForm (stationaryLineAverage A q) a θ f := by
  apply stationarySignedFourierForm_eq_of_axial_coeff_subset
  · intro g
    simp only [stationaryLineAverage_coefficient, axialEffectiveTensor_coefficient]
  · rw [stationaryLineAverage_shifts, stationaryLineAverage_shifts, axialEffectiveTensor_shifts]
    intro g hg
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1,
      (Finset.mem_filter.mp hg).2⟩

end PeriodicAcoustic.Class60
