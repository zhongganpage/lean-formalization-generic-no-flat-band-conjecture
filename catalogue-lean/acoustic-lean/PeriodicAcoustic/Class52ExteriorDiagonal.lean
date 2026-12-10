import PeriodicAcoustic.Class52PhysicalSquares

/-! The exact finite/exterior diagonal split for the Class 52 lower
comparison, including strict positivity on nonzero exterior mass. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

def shiftedPhysicalStencilDiagonalTerm (γ₁ γ₂ e : ℝ) (f : CellL2) (r : Index) : ℝ :=
  Real.pi^2*(physicalStencilDiagonal γ₁ γ₂ r-e)*‖mFourierCoeff f r‖^2

/-- The omitted diagonal keeps the whole Fourier complement of F. -/
def physicalStencilExterior (γ₁ γ₂ e : ℝ) (F : Finset Index) (f : CellL2) : ℝ :=
  ∑' r : ↑(F : Set Index)ᶜ, shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e f r

theorem shiftedPhysicalStencilDiagonal_hasSum (k : Phase) (γ₁ γ₂ e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) :
    HasSum (shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e u.val)
      ((1/50)*‖u.grad 0‖^2+‖u.grad 1‖^2+‖u.grad 2‖^2-e*Real.pi^2*‖u.val‖^2) := by
  have hs := ((((Class49.Transverse.sq_sum (u.grad 0)).mul_left (1/50 : ℝ)).add
    (Class49.Transverse.sq_sum (u.grad 1))).add (Class49.Transverse.sq_sum (u.grad 2))).sub
    ((Class49.Transverse.sq_sum u.val).mul_left (e*Real.pi^2))
  apply hs.congr_fun
  intro r
  simp only [u.grad_coeff,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,momentum,
    hk₀,hk₁,hk₂,add_zero,shiftedPhysicalStencilDiagonalTerm,physicalStencilDiagonal]
  ring

theorem shiftedPhysicalStencilDiagonal_split (k : Phase) (γ₁ γ₂ e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) :
    (∑' r, shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e u.val r) =
      (∑ r ∈ F, shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e u.val r)+
        physicalStencilExterior γ₁ γ₂ e F u.val := by
  have hs := (shiftedPhysicalStencilDiagonal_hasSum k γ₁ γ₂ e hk₀ hk₁ hk₂ u).summable
  exact (hs.sum_add_tsum_compl (s := F)).symm

private theorem exteriorTerm_nonneg (γ₁ γ₂ e upper : ℝ) (F : Finset Index) (f : CellL2)
    (hmean : ZeroAxialMean f) (hEnergy : e ≤ upper)
    (hF : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ upper → r ∈ F)
    (r : ↑(F : Set Index)ᶜ) : 0 ≤ shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e f r := by
  by_cases h0 : (r : Index) 0 = 0
  · simp [shiftedPhysicalStencilDiagonalTerm,hmean r h0]
  · have hd : upper < physicalStencilDiagonal γ₁ γ₂ r :=
      lt_of_not_ge (fun h => r.property (hF r h0 h))
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hEnergy.trans hd.le))) (sq_nonneg _)

theorem physicalStencilExterior_nonneg (γ₁ γ₂ e upper : ℝ) (F : Finset Index) (f : CellL2)
    (hmean : ZeroAxialMean f) (hEnergy : e ≤ upper)
    (hF : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ upper → r ∈ F) :
    0 ≤ physicalStencilExterior γ₁ γ₂ e F f :=
  tsum_nonneg (exteriorTerm_nonneg γ₁ γ₂ e upper F f hmean hEnergy hF)

/-- A retained set containing all active low diagonal modes has a
strictly positive exterior form as soon as there is exterior Fourier mass. -/
theorem physicalStencilExterior_pos (k : Phase) (γ₁ γ₂ e upper : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) (hmean : ZeroAxialMean u.val)
    (hEnergy : e ≤ upper)
    (hF : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ upper → r ∈ F)
    (hOutside : ∃ r ∉ F, mFourierCoeff u.val r ≠ 0) :
    0 < physicalStencilExterior γ₁ γ₂ e F u.val := by
  obtain ⟨r,hr,hc⟩ := hOutside
  have h0 : r 0 ≠ 0 := fun hh => hc (hmean r hh)
  have hd : upper < physicalStencilDiagonal γ₁ γ₂ r :=
    lt_of_not_ge (fun h => hr (hF r h0 h))
  have hs := (shiftedPhysicalStencilDiagonal_hasSum k γ₁ γ₂ e hk₀ hk₁ hk₂ u).summable
  exact (hs.subtype ((F : Set Index)ᶜ)).tsum_pos
    (exteriorTerm_nonneg γ₁ γ₂ e upper F u.val hmean hEnergy hF) ⟨r,hr⟩
    (mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (sub_pos.mpr (hEnergy.trans_lt hd)))
      (sq_pos_of_pos (norm_pos_iff.mpr hc)))

/-- The normalized finite lower terms and exact exterior remainder
bound the energy-shifted physical quadratic form. -/
theorem weakForm_sub_energy_retained_split (k : Phase) (γ₁ γ₂ e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (u : FormVector k) (F : Finset Index) (O : Fin 5 → Finset Index)
    (hO : ∀ j l, l ∈ O j → retainStencilOutput (squareStencil j) F l) :
    ((∑ r ∈ F, shiftedPhysicalStencilDiagonalTerm γ₁ γ₂ e u.val r)+
        ∑ j : Fin 5, ∑ l ∈ O j, Real.pi^2*((squareWeightNumerator j : ℝ)/50)*
          ‖restrictedNormalizedStencilOutput (squareStencil j) F u.val l‖^2)+
      physicalStencilExterior γ₁ γ₂ e F u.val ≤
      (weakForm tensor.field u u).re-e*Real.pi^2*‖u.val‖^2 := by
  have hsplit := shiftedPhysicalStencilDiagonal_split k γ₁ γ₂ e hk₀ hk₁ hk₂ u F
  have he := (shiftedPhysicalStencilDiagonal_hasSum k γ₁ γ₂ e hk₀ hk₁ hk₂ u).tsum_eq
  have h0 := (shiftedPhysicalStencilDiagonal_hasSum k γ₁ γ₂ 0 hk₀ hk₁ hk₂ u).tsum_eq
  simp only [shiftedPhysicalStencilDiagonalTerm,sub_zero,zero_mul] at h0
  have h := retainedNormalizedStencilOutput_le_weakForm k γ₁ γ₂ hk₀ hk₁ hk₂ u F O hO
  rw [h0] at h
  linarith only [h,he,hsplit]

end PeriodicAcoustic.Class52
