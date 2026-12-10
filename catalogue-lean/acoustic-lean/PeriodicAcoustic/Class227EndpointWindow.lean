import PeriodicAcoustic.Class227FourierSquares
import PeriodicAcoustic.EtaBalancedRayModes

/-! Removing the four exact angular-corner modes and passing the signed
endpoint gap to the fixed-amplitude energy window. -/

noncomputable section

open UnitAddTorus Set
open scoped InnerProductSpace BigOperators ComplexConjugate

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

open private axialHarmonic eta_coeff_offDiagonal eta_coeff_transverse from
  PeriodicAcoustic.EtaBalancedRayModes

/-- The four deleted scalar plane waves in the literal finite box. -/
def Class227PlaneLabel (r : Index) : Prop :=
  r 0 = 0 ∧ (r 1 = -1 ∨ r 1 = 0) ∧ (r 2 = -1 ∨ r 2 = 0)

def Class227PlaneComplement (f : CellL2) : Prop :=
  ∀ r, Class227PlaneLabel r → mFourierCoeff f r = 0

private theorem planeLabel_axial (r : Index) (hr : Class227PlaneLabel r) :
    momentum (etaAngularCornerPhase 0) r 0 = 0 := by
  simp [momentum, etaAngularCornerPhase, hr.1]

private theorem planeLabel_square (r : Index) (hr : Class227PlaneLabel r)
    (j : Fin 3) (hj : j ≠ 0) :
    (momentum (etaAngularCornerPhase 0) r j)^2 = Real.pi^2 := by
  fin_cases j
  · exact (hj rfl).elim
  · rcases hr.2.1 with h | h
    · simp [momentum, etaAngularCornerPhase, h]; ring
    · simp [momentum, etaAngularCornerPhase, h]
  · rcases hr.2.2 with h | h
    · simp [momentum, etaAngularCornerPhase, h]; ring
    · simp [momentum, etaAngularCornerPhase, h]

theorem class227_planeMode_weakEquation (ε : ℝ) (r : Index) (hr : Class227PlaneLabel r)
    (v : FormVector (etaAngularCornerPhase 0)) :
    weakForm (etaField ε) v (modeVector (etaAngularCornerPhase 0) r) =
      (2*Real.pi^2 : ℝ) * inner ℂ v.val (modeVector (etaAngularCornerPhase 0) r).val := by
  apply weak_equation_of_mode_tests (etaField_bounded ε)
  intro m
  let k := etaAngularCornerPhase 0
  change weakForm (etaField ε) (modeVector k m) (modeVector k r) = _
  have hr0 : momentum k r 0 = 0 := planeLabel_axial r hr
  have hr1 : (momentum k r 1)^2 = Real.pi^2 := planeLabel_square r hr 1 (by decide)
  have hr2 : (momentum k r 2)^2 = Real.pi^2 := planeLabel_square r hr 2 (by decide)
  rw [← etaRealTensor_field_eq, weakForm_matrix_element]
  simp only [Fin.sum_univ_three, eta_coeff_offDiagonal ε _ 0 1 (by decide),
    eta_coeff_offDiagonal ε _ 0 2 (by decide), eta_coeff_offDiagonal ε _ 1 2 (by decide),
    eta_coeff_offDiagonal ε _ 2 1 (by decide), hr0, Complex.ofReal_zero, mul_zero, zero_mul,
    zero_add, add_zero, eta_coeff_transverse ε _ 1 (by decide), eta_coeff_transverse ε _ 2 (by decide)]
  simp only [show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  have hinner : inner ℂ (modeVector k m).val (modeVector k r).val = if m = r then 1 else 0 :=
    (orthonormal_iff_ite.mp (mFourierBasis (d := Fin 3)).orthonormal) m r
  rw [hinner]
  by_cases h : m-r = 0
  · obtain rfl : m = r := sub_eq_zero.mp h
    have hg0 : axialHarmonic ≠ (0 : Index) := by decide +kernel
    have hng0 : -axialHarmonic ≠ (0 : Index) := neg_ne_zero.mpr hg0
    simp only [sub_self, hng0, hg0, ite_false, ite_true, mul_one]
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) hr1
    have h2 := congrArg (fun x : ℝ => (x : ℂ)) hr2
    push_cast at h1 h2
    push_cast
    linear_combination h1 + h2
  · have hmr : m ≠ r := sub_ne_zero.mp h
    simp only [h, hmr, ite_false, zero_add, mul_zero]
    have hrows (hs : axialHarmonic = m-r ∨ -axialHarmonic = m-r) : m 1 = r 1 ∧ m 2 = r 2 := by
      rcases hs with hs | hs
      · have h1 := congrFun hs 1
        have h2 := congrFun hs 2
        simp [axialHarmonic, Class49.g] at h1 h2
        omega
      · have h1 := congrFun hs 1
        have h2 := congrFun hs 2
        simp [axialHarmonic, Class49.g] at h1 h2
        omega
    by_cases hh : m 1 = r 1 ∧ m 2 = r 2
    · have hm1 : momentum k m 1 = momentum k r 1 := by simp [momentum, hh.1]
      have hm2 : momentum k m 2 = momentum k r 2 := by simp [momentum, hh.2]
      have hs : (momentum k r 1)^2 = (momentum k r 2)^2 := hr1.trans hr2.symm
      have hsC := congrArg (fun x : ℝ => (x : ℂ)) hs
      push_cast at hsC
      rw [hm1,hm2]
      split_ifs <;> push_cast <;> ring_nf <;> rw [hsC] <;> ring
    · have hp : axialHarmonic ≠ m-r := fun hp => hh (hrows (Or.inl hp))
      have hn : -axialHarmonic ≠ m-r := fun hn => hh (hrows (Or.inr hn))
      simp [hp, hn]

theorem class227_planeComplement_of_weakEquation (ε E : ℝ) (hE : E ≠ 2*Real.pi^2)
    (u : FormVector (etaAngularCornerPhase 0))
    (hu : ∀ v, weakForm (etaField ε) v u = (E : ℂ) * inner ℂ v.val u.val) :
    Class227PlaneComplement u.val := by
  intro r hr
  let v := modeVector (etaAngularCornerPhase 0) r
  have hmode := congrArg (starRingEnd ℂ) (class227_planeMode_weakEquation ε r hr u)
  simp only [weakForm_conjugate (etaField_symmetric ε), map_mul, Complex.conj_ofReal,
    inner_conj_symm] at hmode
  have hs : (E : ℂ) * inner ℂ v.val u.val = (2*Real.pi^2 : ℝ) * inner ℂ v.val u.val :=
    (hu v).symm.trans hmode
  have hz : inner ℂ v.val u.val = 0 := by
    by_contra hn
    exact hE (Complex.ofReal_injective (mul_right_cancel₀ hn hs))
  rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  exact hz

/-- A strict complementary gap at the two comparison endpoints suffices
for the full literal closed energy window at every fixed elliptic amplitude. -/
theorem noFlatOn_class227_of_two_endpoint_gaps (ε : ℝ) (hε : |ε| < 1)
    (hgap : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ u : FormVector (etaAngularCornerPhase 0), u.val ≠ 0 → Class227PlaneComplement u.val →
      ((104/25 : ℝ)*Real.pi^2) * ‖u.val‖^2 < (weakForm (etaField s) u u).re) :
    NoFlatOn (etaField ε) (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE hflat
  by_cases hplane : E = 2 * Real.pi^2
  · subst E
    have ht (n : ℤ) : 2 * Real.pi * (n : ℝ) + Real.pi ≠ 0 := by
      rw [show 2 * Real.pi * (n : ℝ) + Real.pi = Real.pi * (2*(n : ℝ)+1) by ring]
      apply mul_ne_zero Real.pi_ne_zero
      exact_mod_cast (show 2*n+1 ≠ 0 by omega)
    exact etaField_omits_angularCorner_planeEnergy ε Real.pi hε.le ht
      (hflat (etaAngularCornerPhase Real.pi))
  · obtain ⟨u, hn, hu⟩ := hflat (etaAngularCornerPhase 0)
    have hz := class227_planeComplement_of_weakEquation ε E hplane u hu
    have hp := hgap 1 (Or.inl rfl) u hn hz
    have hm := hgap (-1) (Or.inr rfl) u hn hz
    have hL : ((104/25 : ℝ)*Real.pi^2) * ‖u.val‖^2 <
        min (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re := lt_min hp hm
    have hmin := eta_weakForm_lower_of_endpoint_lowers hε.le u
      (min_le_left (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re)
      (min_le_right (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re)
    have hupper := mul_le_mul_of_nonneg_right hE.2 (sq_nonneg ‖u.val‖)
    have heq := congrArg Complex.re (hu u)
    have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hi] at heq
    linarith only [hmin, hL, hupper, heq]

end PeriodicAcoustic.Inertia.R159
