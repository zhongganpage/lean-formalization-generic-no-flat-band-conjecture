import PeriodicAcoustic.Class52InertiaTail

/-! A positive lower comparison covers all energies below its upper
endpoint, including the part preceding the first listed interval. -/

noncomputable section

open UnitAddTorus MeasureTheory Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace PeriodicAcoustic.Class52

open Class49

attribute [local instance] circleHaarMeasureSpace

/-- A positive finite lower matrix and the exact exterior exclude a
nonzero mean-zero weak eigenvector at every energy below the endpoint. -/
theorem not_exists_meanZero_weakFibre_of_positive_lower
    (k : Phase) (γ₁ γ₂ u e : ℝ)
    (hk₀ : k 0 = 0) (hk₁ : k 1 = Real.pi*γ₁) (hk₂ : k 2 = Real.pi*γ₂)
    (he : e ≤ u)
    (F : Finset Index)
    (hF : ∀ r : Index, r 0 ≠ 0 → physicalStencilDiagonal γ₁ γ₂ r ≤ u → r ∈ F)
    (O : Fin 5 → Finset Index)
    (hO : ∀ j s, s ∈ O j → retainStencilOutput (squareStencil j) F s)
    (hP : ∀ i, 0 < (finiteStencilMatrix_isHermitian γ₁ γ₂ u F O).eigenvalues i) :
    ¬ ∃ f : FormVector k, f.val ≠ 0 ∧ ZeroAxialMean f.val ∧
      ∀ v, weakForm tensor.field v f = ((Real.pi^2*e : ℝ) : ℂ)*inner ℂ v.val f.val := by
  classical
  rintro ⟨f,hf,hMean,hw⟩
  let z : F → ℂ := fun r => mFourierCoeff f.val r
  let M := finiteStencilMatrix γ₁ γ₂ u F O
  let hM := finiteStencilMatrix_isHermitian γ₁ γ₂ u F O
  have hLower := finiteStencilForm_add_exterior_le k γ₁ γ₂ u hk₀ hk₁ hk₂ f F O hO
  change Real.pi^2*finiteStencilForm γ₁ γ₂ u F O z + _ ≤ _ at hLower
  have hm := norm_sq_eq_re_inner (𝕜 := ℂ) f.val
  rw [RCLike.re_eq_complex_re] at hm
  rw [← finiteStencilMatrix_quadratic,hw f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,← hm] at hLower
  have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg Real.pi))
    (sq_nonneg ‖f.val‖)
  have hex := physicalStencilExterior_nonneg γ₁ γ₂ u u F f.val hMean le_rfl hF
  by_cases hz : z = 0
  · have hOut : ∃ r ∉ F, mFourierCoeff f.val r ≠ 0 := by
      by_contra! hAll
      apply hf
      apply value_eq_zero_of_coefficients
      intro r
      by_cases hr : r ∈ F
      · exact congrFun hz ⟨r,hr⟩
      · exact hAll r hr
    have hExt := physicalStencilExterior_pos k γ₁ γ₂ u u hk₀ hk₁ hk₂ f F hMean le_rfl hF hOut
    simp only [hz,Matrix.mulVec_zero,dotProduct_zero,Complex.zero_re] at hLower
    linarith only [hLower,he',hExt]
  · have hq : 0 < (star z ⬝ᵥ M *ᵥ z).re := by
      rw [Inertia.hermitian_quadratic_eq_sum_eigenCoordinates hM]
      have hC : Inertia.eigenCoordinates hM z ≠ 0 := fun hh =>
        hz ((Inertia.eigenCoordinates hM).injective (hh.trans (map_zero _).symm))
      obtain ⟨i,hi⟩ : ∃ i, Inertia.eigenCoordinates hM z i ≠ 0 := by
        by_contra! h
        exact hC (funext h)
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hP i).le (sq_nonneg _))
        ⟨i,Finset.mem_univ _,mul_pos (hP i) (sq_pos_of_pos (norm_pos_iff.mpr hi))⟩
    have hq' := mul_pos (sq_pos_of_pos Real.pi_pos) hq
    linarith only [hLower,he',hex,hq']

end PeriodicAcoustic.Class52
