import PeriodicAcoustic.Class52PhysicalSquares

/-! The upper Class 52 matrix is the physical form on the finite Fourier
trial space. Its terms come only from the outputs reached from that space. -/

noncomputable section

open UnitAddTorus MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- A zero extension of the finite input coefficients. -/
def extendCoefficients (F : Finset Index) (z : F → ℂ) (r : Index) : ℂ :=
  if hr : r ∈ F then z ⟨r, hr⟩ else 0

/-- All output labels reached by a finite stencil on the finite trial set. -/
def reachedStencilOutputs (L : List (Index × ℂ)) (F : Finset Index) : Finset Index :=
  F.biUnion fun r => L.toFinset.image fun p => r+p.1

/-- One differentiated row of a finite Fourier trial vector in normalized units. -/
def finiteStencilRow (L : List (Index × ℂ)) (F : Finset Index) (l : Index) (z : F → ℂ) : ℂ :=
  (L.map fun p => p.2 * (((l-p.1) 0 : ℂ) * extendCoefficients F z (l-p.1))).sum

/-- Extension by zero makes every unreachable row vanish exactly. -/
theorem finiteStencilRow_zero_of_not_reached (L : List (Index × ℂ)) (F : Finset Index)
    (l : Index) (z : F → ℂ) (h : l ∉ reachedStencilOutputs L F) :
    finiteStencilRow L F l z = 0 := by
  unfold finiteStencilRow
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  have hz : l-p.1 ∉ F := by
    intro hr
    apply h
    apply Finset.mem_biUnion.mpr
    exact ⟨l-p.1, hr, Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,sub_add_cancel l p.1⟩⟩
  simp [extendCoefficients,hz]

theorem finiteStencilRow_eq_restricted (L : List (Index × ℂ)) (F : Finset Index)
    (f : CellL2) (l : Index) :
    finiteStencilRow L F l (fun r => mFourierCoeff f r) =
      restrictedNormalizedStencilOutput L F f l := by
  unfold finiteStencilRow restrictedNormalizedStencilOutput
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hp : l-p.1 ∈ F <;> simp [extendCoefficients,hp]

/-- The finite trial or retention quadratic form, shifted by an endpoint. -/
def finiteStencilForm (γ₁ γ₂ e : ℝ) (F : Finset Index) (O : Fin 5 → Finset Index)
    (z : F → ℂ) : ℝ :=
  (∑ r : F, (physicalStencilDiagonal γ₁ γ₂ r-e)*‖z r‖^2) +
    ∑ j : Fin 5, ∑ l ∈ O j,
      ((squareWeightNumerator j : ℝ)/50)*‖finiteStencilRow (squareStencil j) F l z‖^2

/-- On a finite Fourier-supported physical state, the finite input extension
and the exact differentiated rows agree at every output. -/
theorem finiteStencilRow_eq_normalized_of_supported (L : List (Index × ℂ))
    (F : Finset Index) (f : CellL2) (hf : ∀ r ∉ F, mFourierCoeff f r = 0) (l : Index) :
    finiteStencilRow L F l (fun r => mFourierCoeff f r) = normalizedStencilOutput L f l := by
  unfold finiteStencilRow normalizedStencilOutput
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases hp : l-p.1 ∈ F <;> simp [extendCoefficients,hp,hf]

/-- The principal upper comparison is exactly the physical shifted form on
the finite trial states, including all reached stencil outputs. -/
theorem weakForm_sub_energy_eq_finiteStencilForm_of_supported (k : Phase) (γ₁ γ₂ e : ℝ)
    (hk0 : k 0 = 0) (hk1 : k 1 = Real.pi*γ₁) (hk2 : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) (hu : ∀ r ∉ F, mFourierCoeff u.val r = 0) :
    (weakForm tensor.field u u).re - (Real.pi^2*e)*‖u.val‖^2 =
      Real.pi^2*finiteStencilForm γ₁ γ₂ e F
        (fun j => reachedStencilOutputs (squareStencil j) F)
        (fun r => mFourierCoeff u.val r) := by
  classical
  let c : Index → ℂ := mFourierCoeff u.val
  let O (j : Fin 5) := reachedStencilOutputs (squareStencil j) F
  rw [weakForm_eq_normalizedStencilOutput k γ₁ γ₂ hk0 hk1 hk2, ← mass_eq_norm, mass]
  have hD : (∑' r, Real.pi^2 * physicalStencilDiagonal γ₁ γ₂ r * ‖c r‖^2) =
      ∑ r ∈ F, Real.pi^2 * physicalStencilDiagonal γ₁ γ₂ r * ‖c r‖^2 := by
    apply tsum_eq_sum
    intro r hr
    simp [c,hu r hr]
  have hMass : (∑' r, ‖c r‖^2) = ∑ r ∈ F, ‖c r‖^2 := by
    apply tsum_eq_sum
    intro r hr
    simp [c,hu r hr]
  have hOut (j : Fin 5) :
      (∑' l, Real.pi^2 * ((squareWeightNumerator j : ℝ) / 50) *
          ‖normalizedStencilOutput (squareStencil j) u.val l‖^2) =
        ∑ l ∈ O j, Real.pi^2 * ((squareWeightNumerator j : ℝ) / 50) *
          ‖finiteStencilRow (squareStencil j) F l (fun r => c r)‖^2 := by
    simp_rw [← finiteStencilRow_eq_normalized_of_supported _ _ _ hu]
    apply tsum_eq_sum
    intro l hl
    simp [finiteStencilRow_zero_of_not_reached _ _ _ _ hl]
  change _ = Real.pi^2*finiteStencilForm γ₁ γ₂ e F O (fun r => c r)
  rw [hD,hMass]
  simp_rw [hOut]
  unfold finiteStencilForm
  rw [add_sub_right_comm, Finset.sum_coe_sort F
    (fun r : Index => (physicalStencilDiagonal γ₁ γ₂ r-e)*‖c r‖^2)]
  simp only [mul_add, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring

end PeriodicAcoustic.Class52
