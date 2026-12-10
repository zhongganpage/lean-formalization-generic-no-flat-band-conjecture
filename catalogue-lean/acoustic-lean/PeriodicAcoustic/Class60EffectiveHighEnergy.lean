import PeriodicAcoustic.Class60EffectiveSupport

/-! The full physical high-energy theorem with tests on exactly the
effective nonzero transverse support. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class60

theorem mem_effectiveShellShifts_iff (A : TrigTensor) (q : TransverseLattice) :
    q ∈ shellSymShifts (stationaryTransverseShifts (axialEffectiveTensor A)) ↔
      q = 0 ∨ EffectiveTransverseShift A q := by
  classical
  let B := axialEffectiveTensor A
  have hsub (r : TransverseLattice) (hr : r ∈ stationaryTransverseShifts B) :
      r = 0 ∨ EffectiveTransverseShift A r := by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
    change g ∈ stationaryShifts (axialEffectiveTensor A) at hg
    rw [axialEffectiveTensor_shifts] at hg
    exact (Finset.mem_filter.mp hg).2
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hq | hq
    · exact hsub q hq
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
      rcases hsub r hr with rfl | hr
      · exact Or.inl (neg_zero)
      · exact Or.inr ((effectiveTransverseShift_neg A r).mpr hr)
  · rintro (rfl | ⟨g, hg, hg₀⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, rfl⟩)
    · have hg' : g ∈ stationaryShifts B := by
        by_contra hc
        exact hg₀ ((axialEffectiveTensor_coefficient A g).symm.trans
          (stationaryCoefficient_eq_zero_outside B g hc))
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, hg', hg⟩)

private theorem isUnit_complexFormPencil_congr_field {A B : Field} (h : A = B)
    (hA : BoundedField A) (hB : BoundedField B) (E : ℝ) (z : Fin 3 → ℂ) :
    IsUnit (complexFormPencil A hA E z) ↔ IsUnit (complexFormPencil B hB E z) := by
  subst B
  rfl

/-- For a positive finite-Fourier axial profile and a positive definite
constant transverse matrix, common signed graph tests on the actual
nonzero transverse directions give uniform physical high-energy
invertibility at the prescribed complex axial phase. -/
theorem exists_stationaryTensor_isUnit_physical_highEnergy_of_effective_line_tests (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (hα : ∀ x, 0 < A.field x 0 0) (a θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hline : ∀ q, q ≠ 0 → EffectiveTransverseShift A q →
      ∃ r : TransverseLattice, r ≠ 0 ∧ transverseDet q r = 0 ∧ ∀ u : formGraph 0,
        δ * ‖formGraphValue 0 u‖ ^ 2 ≤ stationarySignedFourierForm (stationaryLineAverage A r)
          a θ (mFourierCoeff (formGraphValue 0 u)))
    (hzero : (∀ q, EffectiveTransverseShift A q → q = 0) →
      ∀ u : formGraph 0, δ * ‖formGraphValue 0 u‖ ^ 2 ≤
        stationarySignedFourierForm A a θ (mFourierCoeff (formGraphValue 0 u))) :
    ∃ E₀ : ℝ, ∀ E ≥ E₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil (stationaryTensor A C hC).field
        (stationaryTensor A C hC).boundedField E (normalizedStationaryPhase a θ β)) := by
  let B := axialEffectiveTensor A
  have hαB : ∀ x, 0 < B.field x 0 0 := by
    intro x
    change 0 < (axialEffectiveTensor A).field x 0 0
    rw [axialEffectiveTensor_field_axial]
    exact hα x
  obtain ⟨E₀, hE₀⟩ := exists_stationaryTensor_isUnit_physical_highEnergy_of_graph_tests B C hC hpos
    hαB a θ δ hθ hδ
    (fun q hq hq₀ => by
      have he : EffectiveTransverseShift A q :=
        ((mem_effectiveShellShifts_iff A q).mp hq).resolve_left hq₀
      obtain ⟨r, hr, hqr, ht⟩ := hline q hq₀ he
      refine ⟨r, hr, hqr, ?_⟩
      intro u
      change _ ≤ stationarySignedFourierForm (stationaryLineAverage (axialEffectiveTensor A) r)
        a θ (mFourierCoeff (formGraphValue 0 u))
      rw [stationarySignedFourierForm_line_axialEffective]
      exact ht u)
    (fun hB u => by
      change _ ≤ stationarySignedFourierForm (axialEffectiveTensor A) a θ
        (mFourierCoeff (formGraphValue 0 u))
      rw [stationarySignedFourierForm_axialEffective]
      exact hzero (fun q hq => hB q ((mem_effectiveShellShifts_iff A q).mpr (Or.inr hq))) u)
  refine ⟨E₀, fun E hE β => ?_⟩
  exact (isUnit_complexFormPencil_congr_field (stationaryTensor_axialEffective_field A C hC)
    (stationaryTensor B C hC).boundedField (stationaryTensor A C hC).boundedField E
    (normalizedStationaryPhase a θ β)).mp (hE₀ E hE β)

end PeriodicAcoustic.Class60
