import PeriodicAcoustic.Class227PhysicalReduction
import PeriodicAcoustic.Class42AxialResolventDifference
import PeriodicAcoustic.PassiveSliceFubini

/-! Monotonicity for the prescribed transverse block with a pointwise
raised axial coefficient. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped BigOperators InnerProductSpace ComplexConjugate ComplexOrder

namespace PeriodicAcoustic.Inertia.R159

attribute [local instance] circleHaarMeasureSpace

open private planeLabel_axial from PeriodicAcoustic.Class227EndpointWindow

private theorem axialReplacement_form_lower (A B : Field)
    (hA : BoundedField A) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d) (hd0 : ∀ x, 0 ≤ d x)
    (hRep : ∀ x i j, B x i j = A x i j + (if i = 0 ∧ j = 0 then d x else 0))
    {k : Phase} (u : FormVector k) :
    (weakForm A u u).re ≤ (weakForm B u u).re := by
  rw [Class42.weakForm_axialReplacement A B hA hB d hd hRep, Complex.add_re,
    (potentialOperator_re_eq_weighted_integral d hd (u.grad 0)).2]
  exact le_add_of_nonneg_right (integral_nonneg fun x => mul_nonneg (hd0 x) (sq_nonneg _))

private theorem raised_mode_weakEquation (ε : ℝ) (B : Field) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d)
    (hRep : ∀ x i j, B x i j = etaField ε x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (r : Index) (hr : Class227PlaneLabel r) (u : FormVector (etaAngularCornerPhase 0)) :
    weakForm B u (modeVector (etaAngularCornerPhase 0) r) =
      (2*Real.pi^2 : ℝ) * inner ℂ u.val (modeVector (etaAngularCornerPhase 0) r).val := by
  have hg : (modeVector (etaAngularCornerPhase 0) r).grad 0 = 0 := by
    change ((momentum (etaAngularCornerPhase 0) r 0 : ℝ) : ℂ) • mFourierBasis r = 0
    rw [planeLabel_axial r hr, Complex.ofReal_zero, zero_smul]
  rw [Class42.weakForm_axialReplacement _ B (etaField_bounded ε) hB d hd hRep, hg,
    map_zero, inner_zero_right, add_zero]
  exact class227_planeMode_weakEquation ε r hr u

theorem noFlatOn_class227_raisedAxial_of_finite_and_exterior (ε : ℝ) (hε : |ε| < 1)
    (B : Field) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d) (hd0 : ∀ x, 0 ≤ d x)
    (hRep : ∀ x i j, B x i j = etaField ε x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (g : ℝ) (hge : (104/25 : ℝ) < g) (hExterior : Class227ExteriorBound g)
    (hCore : ∀ s : ℝ, (s = 1 ∨ s = -1) → (class227CoreMatrix s (104/25)).PosDef) :
    NoFlatOn B (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  have hSym (x : Cell) (i j : Fin 3) : B x i j = B x j i := by
    rw [hRep, hRep, etaField_symmetric]
    simp [and_comm]
  apply (noFlatOn_iff_not_flat _ _).mpr
  intro E hE hflat
  by_cases hplane : E = 2*Real.pi^2
  · subst E
    obtain ⟨u,hu,hw⟩ := hflat (etaAngularCornerPhase Real.pi)
    have h := (etaField_angularCorner_floor ε Real.pi hε.le u).trans
      (axialReplacement_form_lower _ _ (etaField_bounded ε) hB d hd hd0 hRep u)
    have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [hw u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hi] at h
    have hg : u.grad 0 = 0 := norm_eq_zero.mp (by nlinarith only [h, norm_nonneg (u.grad 0)])
    apply hu
    apply mFourierBasis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    rw [mFourierBasis_repr]
    have h := u.grad_coeff 0 n
    rw [← coefficientCLM_apply, hg, map_zero] at h
    have hh : (momentum (etaAngularCornerPhase Real.pi) n 0 : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      change 2 * Real.pi * (n 0 : ℝ) + Real.pi ≠ 0
      rw [show 2 * Real.pi * (n 0 : ℝ) + Real.pi = Real.pi*(2*(n 0 : ℝ)+1) by ring]
      exact mul_ne_zero Real.pi_ne_zero (by exact_mod_cast (show 2*n 0+1 ≠ 0 by omega))
    exact (mul_eq_zero.mp h.symm).resolve_left hh
  · obtain ⟨u,hn,hu⟩ := hflat (etaAngularCornerPhase 0)
    have hz : Class227PlaneComplement u.val := by
      intro r hr
      let v := modeVector (etaAngularCornerPhase 0) r
      have hm := congrArg (starRingEnd ℂ) (raised_mode_weakEquation ε B hB d hd hRep r hr u)
      simp only [weakForm_conjugate hSym, map_mul, Complex.conj_ofReal, inner_conj_symm] at hm
      have he := (hu v).symm.trans hm
      rw [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
      change inner ℂ v.val u.val = 0
      by_contra hn
      exact hplane (Complex.ofReal_injective (mul_right_cancel₀ hn he))
    have hp := class227_endpoint_gap_of_core_and_exterior 1 (104/25) g (Or.inl rfl) hge
      (hCore 1 (Or.inl rfl)) hExterior u hn hz
    have hm := class227_endpoint_gap_of_core_and_exterior (-1) (104/25) g (Or.inr rfl) hge
      (hCore (-1) (Or.inr rfl)) hExterior u hn hz
    have hL : ((104/25 : ℝ)*Real.pi^2) * ‖u.val‖^2 <
        min (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re := lt_min hp hm
    have hmin := eta_weakForm_lower_of_endpoint_lowers hε.le u
      (min_le_left (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re)
      (min_le_right (weakForm (etaField 1) u u).re (weakForm (etaField (-1)) u u).re)
    have hForm := hmin.trans (axialReplacement_form_lower _ _ (etaField_bounded ε) hB d hd hd0 hRep u)
    have hupper := mul_le_mul_of_nonneg_right hE.2 (sq_nonneg ‖u.val‖)
    have heq := congrArg Complex.re (hu u)
    have hi : (inner ℂ u.val u.val).re = ‖u.val‖^2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hi] at heq
    linarith only [hForm, hL, hupper, heq]

end PeriodicAcoustic.Inertia.R159
