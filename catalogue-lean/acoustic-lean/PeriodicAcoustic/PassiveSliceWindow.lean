import PeriodicAcoustic.PassiveSliceFubini
import PeriodicAcoustic.PassiveMeanPotential

/-! A variable passive floor enters the physical energy bound through
the single scalar function `ν+V−Eρ`. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem weakForm_re_le_of_ae_pairing_le {A C : Field} (hA : BoundedField A) (hC : BoundedField C)
    (hcomparison : ∀ᵐ x ∂(volume : Measure Cell), ∀ z,
      (pairing C x z z).re ≤ (pairing A x z z).re)
    {k : Phase} (u : FormVector k) : (weakForm C u u).re ≤ (weakForm A u u).re := by
  obtain ⟨hCi,hCe⟩ := weakForm_re_eq_integral_pairing C hC u
  obtain ⟨hAi,hAe⟩ := weakForm_re_eq_integral_pairing A hA u
  rw [hCe,hAe]
  exact integral_mono_ae hCi hAi (hcomparison.mono fun x hx => hx _)

theorem passiveSlice_weighted_gap {N V ρ : Cell → ℝ} (hN : BoundedPotential N)
    (hV : BoundedPotential V) (hρ : BoundedPotential ρ) {δ E : ℝ}
    (hbound : ∀ᵐ x ∂(volume : Measure Cell), δ ≤ N x + V x - E*ρ x) (f : CellL2) :
    δ*‖f‖^2 ≤ (inner ℂ f (potentialOperator N hN f)).re +
      (inner ℂ f (potentialOperator V hV f)).re - E*(inner ℂ f (potentialOperator ρ hρ f)).re := by
  obtain ⟨hNi,hNe⟩ := potentialOperator_re_eq_weighted_integral N hN f
  obtain ⟨hVi,hVe⟩ := potentialOperator_re_eq_weighted_integral V hV f
  obtain ⟨hρi,hρe⟩ := potentialOperator_re_eq_weighted_integral ρ hρ f
  have hnorm : ∫ x, ‖f x‖^2 = ‖f‖^2 := (mass_fourierCoeff _).symm.trans (mass_eq_norm _)
  have hi : Integrable (fun x => ‖f x‖^2) := (Lp.memLp f).integrable_norm_pow (by decide : 2 ≠ 0)
  calc
    _ = ∫ x, δ*‖f x‖^2 := by rw [integral_const_mul,hnorm]
    _ ≤ ∫ x, N x*‖f x‖^2+V x*‖f x‖^2-E*(ρ x*‖f x‖^2) := by
      apply integral_mono_ae (hi.const_mul δ) ((hNi.add hVi).sub (hρi.const_mul E))
      filter_upwards [hbound] with x hx
      change δ*‖f x‖^2 ≤ N x*‖f x‖^2+V x*‖f x‖^2-E*(ρ x*‖f x‖^2)
      rw [← mul_assoc,← add_mul,← sub_mul]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = _ := by
      have hsub := integral_sub (hNi.add hVi) (hρi.const_mul E)
      simp only [Pi.add_apply] at hsub
      rw [hsub,integral_add hNi hVi,integral_const_mul,hNe,hVe,hρe]

/-- A ratio floor at a higher energy gives a strict positive real form
margin at each smaller energy if the mass has a positive lower bound. -/
theorem passiveSlice_weighted_gap_of_ratio {N V ρ : Cell → ℝ} {r E a : ℝ}
    (hr : E < r) (ha : 0 < a)
    (hρ : ∀ᵐ x ∂(volume : Measure Cell), a ≤ ρ x)
    (hratio : ∀ᵐ x ∂(volume : Measure Cell), r ≤ (N x + V x)/ρ x) :
    ∃ δ > 0, ∀ᵐ x ∂(volume : Measure Cell), δ ≤ N x + V x - E*ρ x := by
  refine ⟨(r-E)*a,mul_pos (sub_pos.mpr hr) ha,?_⟩
  filter_upwards [hρ,hratio] with x hρx hx
  have hx' := (le_div_iff₀ (ha.trans_le hρx)).mp hx
  exact (mul_le_mul_of_nonneg_left hρx (sub_nonneg.mpr hr.le)).trans (by
    rw [sub_mul]
    exact sub_le_sub_right hx' _)

/-- Variable-slice weighted reduction to the exact active restriction.
The assumed principal comparison can be supplied by pointwise completion of
the square with the passive Schur tensor. -/
theorem TrigTensor.presentWithPotentialAndMass_iff_passiveMean_of_slice_floor
    {A : TrigTensor} {P : Finset (Fin 3)} (hA : A.PassiveSolenoidalData P)
    {k : Phase} (hk : ∀ j ∈ P, k j = 0)
    (C : Field) (hC : BoundedField C)
    (hcomparison : ∀ᵐ x ∂(volume : Measure Cell), ∀ z,
      (pairing C x z z).re ≤ (pairing A.field x z z).re)
    (ν : ActiveCell P → ℝ) (hν : BoundedPotential (passiveSliceLift P ν))
    (hlocal : PassiveSlicePoincare P C ν k)
    (V ρ : Cell → ℝ) (hV : BoundedPotential V) (hρ : BoundedPotential ρ)
    (hVi : PassiveInvariantScalar P V) (hρi : PassiveInvariantScalar P ρ)
    {δ E : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ x ∂(volume : Measure Cell), δ ≤ passiveSliceLift P ν x + V x - E*ρ x) :
    PresentWithPotentialAndMass A.field (potentialOperator V hV) (potentialOperator ρ hρ) k E ↔
      PresentOnPassiveMean A.field (potentialOperator V hV) (potentialOperator ρ hρ) P k E := by
  apply A.presentWithPotentialAndMass_iff_presentOnPassiveMean hA hk (potentialOperator V hV) (potentialOperator ρ hρ) E
    (passiveMeanL2_potentialOperator_commute P V hV hVi)
    (passiveMeanL2_potentialOperator_commute P ρ hρ hρi)
  intro u hu hne
  let w := fibreChart k u
  let f := formGraphValue 0 u
  have hf : f ≠ 0 := fun h => hne (formGraph_zero_of_value_zero 0 u h)
  have hw : w.val = f := chart_value k u
  have hmean : passiveMeanL2 P w.val = 0 := by
    rw [hw]
    exact (passiveMeanGraph_eq_zero_iff_value_eq_zero P 0 u).mp hu
  have hprim := (weakForm_lower_of_passiveSlicePoincare hC hν hlocal w hmean).trans
    (weakForm_re_le_of_ae_pairing_le A.boundedField hC hcomparison w)
  rw [hw] at hprim
  have hcut := passiveSlice_weighted_gap hν hV hρ hgap f
  have hp := (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hf))).trans_le hcut
  change 0 < (weakForm A.field w w + inner ℂ f (potentialOperator V hV f) -
    (E : ℂ)*inner ℂ f (potentialOperator ρ hρ f)).re
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

end PeriodicAcoustic
