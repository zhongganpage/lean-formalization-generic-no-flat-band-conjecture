import PeriodicAcoustic.Class70IndependentOpticalModulus

/-! Positive integer winding preserves genuine variation of the physical
marked conformal modulus in the independent-profile example. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic.Class70

private theorem winding_surjective (N : ℕ) (hN : 0 < N) :
    Function.Surjective (fun t : UnitAddCircle => N • t) := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective y
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨((x/(N : ℝ) : ℝ) : UnitAddCircle), ?_⟩
  change N • ((x/(N : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul]
  congr 1
  field_simp

theorem exists_distinct_independentMarkedModuli
    (b u : Fin 2 → UnitAddCircle → ℝ) (N : ℕ) (hN : 0 < N)
    (hb : ∀ i x, 0 < b i x) (hu : ∀ i x, 0 < u i x)
    (hU : ∀ j, Continuous (fun y : ℝ => u j y))
    (h : ∃ t s, b 0 t/b 1 t ≠ b 0 s/b 1 s) :
    ∃ t s, independentMarkedModulus b u N t ≠ independentMarkedModulus b u N s := by
  obtain ⟨t,s,hts⟩ := h
  obtain ⟨t',rfl⟩ := winding_surjective N hN t
  obtain ⟨s',rfl⟩ := winding_surjective N hN s
  exact ⟨t',s',independentMarkedModulus_ne b u N t' s' hb hu hU hts⟩

end PeriodicAcoustic.Class70

