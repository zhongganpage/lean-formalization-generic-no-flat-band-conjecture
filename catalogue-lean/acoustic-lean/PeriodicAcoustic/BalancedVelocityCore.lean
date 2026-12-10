import PeriodicAcoustic.EtaBalancedRayModes
import PeriodicAcoustic.Class43FastOscillation
import PeriodicAcoustic.FormGraphShift

/-! The exact velocity along either balanced direction of the literal modulated tensor. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Remark158

open Inertia.R159 Class43
attribute [local instance] circleHaarMeasureSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

private abbrev mode : Index := Class49.g 1 0 0

private def cosWeight (η : ℝ) : CellL2 →L[ℂ] CellL2 :=
  1 + ((η / 2 : ℝ) : ℂ) • (characterL2Mul mode + characterL2Mul (-mode))

private theorem cosWeight_ae (η : ℝ) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell),
      cosWeight η f x = ((1 + η * Class49.cosine mode x : ℝ) : ℂ) * f x := by
  let g := (characterL2Mul mode + characterL2Mul (-mode)) f
  have hg : g = characterL2Mul mode f + characterL2Mul (-mode) f := rfl
  filter_upwards [characterL2Mul_ae mode f, characterL2Mul_ae (-mode) f,
    Lp.coeFn_add (characterL2Mul mode f) (characterL2Mul (-mode) f),
    Lp.coeFn_smul ((η / 2 : ℝ) : ℂ) g, Lp.coeFn_add f (((η / 2 : ℝ) : ℂ) • g)]
    with x h₁ h₂ h₃ h₄ h₅
  change (f + ((η / 2 : ℝ) : ℂ) • g : CellL2) x = _
  rw [h₅, Pi.add_apply, h₄, Pi.smul_apply, smul_eq_mul, hg, h₃, Pi.add_apply, h₁, h₂,
    mFourier_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
    show (Class49.cosine mode x : ℂ) = (mFourier mode x + conj (mFourier mode x)) / 2 from
      Complex.re_eq_add_conj _, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem eta_offdiag_zero (η : ℝ) {i j : Fin 3} (h : i ≠ j) (f : CellL2) :
    fieldEntryCLM (etaField η) (etaField_bounded η) i j f = 0 := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (etaField η) (etaField_bounded η) i j f,
    Lp.coeFn_zero (p := 2) (μ := (volume : Measure Cell)) (E := ℂ)] with x hx hzero
  rw [hx, hzero]
  simp [etaField, h]

private theorem eta_x_eq_cosWeight (η : ℝ) (f : CellL2) :
    fieldEntryCLM (etaField η) (etaField_bounded η) 1 1 f = cosWeight η f := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (etaField η) (etaField_bounded η) 1 1 f, cosWeight_ae η f]
    with x hx hw
  rw [hx, hw]
  rfl

private theorem eta_z_eq_cosWeight (η : ℝ) (f : CellL2) :
    fieldEntryCLM (etaField η) (etaField_bounded η) 2 2 f = cosWeight (-η) f := by
  apply Lp.ext
  filter_upwards [fieldEntryCLM_ae (etaField η) (etaField_bounded η) 2 2 f, cosWeight_ae (-η) f]
    with x hx hw
  rw [hx, hw]
  simp [etaField, sub_eq_add_neg, neg_mul]

private theorem weakForm_eta_sum (η : ℝ) {k : Phase} (v u : FormVector k) :
    weakForm (etaField η) v u =
      inner ℂ (v.grad 0) (fieldEntryCLM (etaField η) (etaField_bounded η) 0 0 (u.grad 0)) +
      inner ℂ (v.grad 1) (cosWeight η (u.grad 1)) + inner ℂ (v.grad 2) (cosWeight (-η) (u.grad 2)) := by
  rw [weakForm_eq_fieldEntryCLM _ (etaField_bounded η)]
  simp only [Fin.sum_univ_three, eta_offdiag_zero η (show (0 : Fin 3) ≠ 1 by decide),
    eta_offdiag_zero η (show (0 : Fin 3) ≠ 2 by decide),
    eta_offdiag_zero η (show (1 : Fin 3) ≠ 0 by decide),
    eta_offdiag_zero η (show (1 : Fin 3) ≠ 2 by decide),
    eta_offdiag_zero η (show (2 : Fin 3) ≠ 0 by decide),
    eta_offdiag_zero η (show (2 : Fin 3) ≠ 1 by decide),
    inner_zero_right, zero_add, add_zero, eta_x_eq_cosWeight, eta_z_eq_cosWeight]

private theorem cosWeight_momentum_pair {k : Phase} (η : ℝ) (j : Fin 3) (hj : mode j = 0)
    (v u : FormVector k) :
    inner ℂ (v.grad j) (cosWeight η u.val) = inner ℂ v.val (cosWeight η (u.grad j)) := by
  let V := (formGraphEquiv k).symm v
  let U := (formGraphEquiv k).symm u
  have h₀ : inner ℂ (v.grad j) u.val = inner ℂ v.val (u.grad j) := formGraphGrad_pairing k j V U
  have hp := character_pairing_momentum_commutator k mode j V U
  have hn := character_pairing_momentum_commutator k (-mode) j V U
  change ((2 * Real.pi * (mode j : ℝ) : ℝ) : ℂ) *
      inner ℂ v.val (characterL2Mul mode u.val) =
    inner ℂ (v.grad j) (characterL2Mul mode u.val) -
      inner ℂ v.val (characterL2Mul mode (u.grad j)) at hp
  change ((2 * Real.pi * ((-mode) j : ℝ) : ℝ) : ℂ) *
      inner ℂ v.val (characterL2Mul (-mode) u.val) =
    inner ℂ (v.grad j) (characterL2Mul (-mode) u.val) -
      inner ℂ v.val (characterL2Mul (-mode) (u.grad j)) at hn
  simp only [Pi.neg_apply, hj, neg_zero, Int.cast_zero, mul_zero, Complex.ofReal_zero,
    zero_mul] at hp hn
  simp only [cosWeight, add_apply, one_apply_eq_self, smul_apply, inner_add_right, inner_smul_right,
    h₀, sub_eq_zero.mp hp.symm, sub_eq_zero.mp hn.symm]

private theorem cosWeight_symmetric (η : ℝ) (f g : CellL2) :
    inner ℂ (cosWeight η f) g = inner ℂ f (cosWeight η g) := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cosWeight_ae η f, cosWeight_ae η g] with x hf hg
  rw [hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private theorem cosWeight_opposite_sum (η : ℝ) (f : CellL2) :
    cosWeight η f + cosWeight (-η) f = (2 : ℂ) • f := by
  let T := characterL2Mul mode + characterL2Mul (-mode)
  change f + ((η / 2 : ℝ) : ℂ) • T f + (f + ((-η / 2 : ℝ) : ℂ) • T f) = _
  rw [neg_div, Complex.ofReal_neg, neg_smul, two_smul]
  abel

/-- The periodic-gauge directional velocity `2 dᵀ A (D+k)` for either sign. -/
def etaBalancedVelocity (η : ℝ) (negative : Bool) {k : Phase} (u : FormVector k) : CellL2 :=
  (2 : ℂ) • (cosWeight η (u.grad 1) +
    ((if negative then (-1 : ℝ) else 1) : ℂ) • cosWeight (-η) (u.grad 2))

def etaBalancedSign (negative : Bool) : ℝ := if negative then -1 else 1

def etaAngularDifference (negative : Bool) {k : Phase} (u : FormVector k) : CellL2 :=
  u.grad 1 - (etaBalancedSign negative : ℂ) • u.grad 2



end PeriodicAcoustic.Remark158
