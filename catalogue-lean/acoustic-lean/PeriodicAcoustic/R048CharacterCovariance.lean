import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic

/-! The characteristic finite-data criterion is intrinsic to the passive
covector and survives an invertible re-marking of its coordinates. -/

namespace PeriodicAcoustic.PassiveJet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

abbrev PassiveCovector := ℂ × ℂ

def passiveQuadratic (a b c : ℂ) (p : PassiveCovector) : ℂ :=
  a*p.1^2+2*b*p.1*p.2+c*p.2^2

def complementarySymbol (C₁ C₂ : V →ₗ[ℂ] W) (p : PassiveCovector) : V →ₗ[ℂ] W :=
  p.1 • C₁ + p.2 • C₂

def CharacteristicInjective (q : PassiveCovector → ℂ)
    (C : PassiveCovector → (V →ₗ[ℂ] W)) : Prop :=
  ∀ p ≠ 0, q p = 0 → Function.Injective (C p)

/-- The two ordinary roots describe all nonzero characteristic covectors
when the pure first-coordinate coefficient does not vanish. -/
theorem characteristic_injective_iff_two_roots (a b c lp lm : ℂ)
    (ha : a ≠ 0) (hl : lp ≠ lm)
    (hp : a*lp^2+2*b*lp+c=0) (hm : a*lm^2+2*b*lm+c=0)
    (C₁ C₂ : V →ₗ[ℂ] W) :
    CharacteristicInjective (passiveQuadratic a b c) (complementarySymbol C₁ C₂) ↔
      Function.Injective (lp • C₁+C₂) ∧ Function.Injective (lm • C₁+C₂) := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have ht := h (lp,1) (by simp) (by simpa [passiveQuadratic] using hp)
      simpa only [complementarySymbol, one_smul] using ht
    · have ht := h (lm,1) (by simp) (by simpa [passiveQuadratic] using hm)
      simpa only [complementarySymbol, one_smul] using ht
  · rintro ⟨hplus,hminus⟩ ⟨x,y⟩ hne hq
    have hs0 : (lp-lm)*(a*(lp+lm)+2*b) = 0 := by linear_combination hp-hm
    have hs : a*(lp+lm)+2*b = 0 := (mul_eq_zero.mp hs0).resolve_left (sub_ne_zero.mpr hl)
    have hc : c=a*lp*lm := by linear_combination hp-lp*hs
    have hy : y ≠ 0 := by
      intro he
      subst y
      have hx : x = 0 := by
        have hz : a*x^2=0 := by simpa [passiveQuadratic] using hq
        by_contra hne
        exact pow_ne_zero 2 hne ((mul_eq_zero.mp hz).resolve_left ha)
      exact hne (by simp [hx])
    have hf : a*(x-lp*y)*(x-lm*y)=0 := by
      change a*x^2+2*b*x*y+c*y^2=0 at hq
      linear_combination hq-x*y*hs-y^2*(sub_eq_zero.mpr hc)
    have hroot : x=lp*y ∨ x=lm*y := by
      rcases mul_eq_zero.mp hf with hs | hs
      · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left ha))
      · exact Or.inr (sub_eq_zero.mp hs)
    have hinj (l : ℂ) (hx : x=l*y) (h : Function.Injective (l • C₁+C₂)) :
        Function.Injective (complementarySymbol C₁ C₂ (x,y)) := by
      have hsym : complementarySymbol C₁ C₂ (x,y) = y • (l • C₁+C₂) := by
        simp only [complementarySymbol,hx,smul_add,smul_smul,mul_comm y l]
      intro u v he
      rw [hsym, LinearMap.smul_apply, LinearMap.smul_apply] at he
      exact h ((smul_right_injective W hy) he)
    exact hroot.elim (fun h => hinj lp h hplus) (fun h => hinj lm h hminus)

/-- Jointly pull back the polynomial and the row symbol by the
covector transformation. The statement applies, in particular, to
the complexification of every real invertible passive re-marking. -/
theorem characteristic_injective_remark_iff
    (L : PassiveCovector ≃ₗ[ℂ] PassiveCovector)
    (q : PassiveCovector → ℂ) (C : PassiveCovector → (V →ₗ[ℂ] W)) :
    CharacteristicInjective (fun p => q (L p)) (fun p => C (L p)) ↔
      CharacteristicInjective q C := by
  constructor
  · intro h p hp hq
    have hn : L.symm p ≠ 0 := fun he => hp (by
      have he' := congrArg L he
      simpa only [LinearEquiv.apply_symm_apply, map_zero] using he')
    simpa only [LinearEquiv.apply_symm_apply] using
      h (L.symm p) hn (by simpa only [LinearEquiv.apply_symm_apply] using hq)
  · intro h p hp hq
    exact h (L p) (fun he => hp (L.injective (by simpa only [map_zero] using he))) hq

private theorem covector_remark_eq (L : PassiveCovector ≃ₗ[ℂ] PassiveCovector)
    (p : PassiveCovector) : L p = p.1 • L (1,0) + p.2 • L (0,1) := by
  have hp : p = p.1 • ((1,0) : PassiveCovector) + p.2 • ((0,1) : PassiveCovector) := by
    ext <;> simp
  calc
    L p = L (p.1 • (1,0) + p.2 • (0,1)) := congrArg L hp
    _ = _ := by rw [map_add, map_smul, map_smul]

/-- The binary quadratic coefficients transform by evaluating the old
symbol on the new basis and its polarized mixed term. -/
theorem passiveQuadratic_remark (L : PassiveCovector ≃ₗ[ℂ] PassiveCovector)
    (a b c : ℂ) (p : PassiveCovector) :
    let u := L (1,0)
    let v := L (0,1)
    passiveQuadratic (passiveQuadratic a b c u)
      (a*u.1*v.1+b*(u.1*v.2+u.2*v.1)+c*u.2*v.2) (passiveQuadratic a b c v) p =
      passiveQuadratic a b c (L p) := by
  rw [covector_remark_eq L p]
  simp only [passiveQuadratic, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The new complementary generators are the old row symbol on the
two new basis covectors. -/
theorem complementarySymbol_remark (L : PassiveCovector ≃ₗ[ℂ] PassiveCovector)
    (C₁ C₂ : V →ₗ[ℂ] W) (p : PassiveCovector) :
    complementarySymbol (complementarySymbol C₁ C₂ (L (1,0)))
      (complementarySymbol C₁ C₂ (L (0,1))) p = complementarySymbol C₁ C₂ (L p) := by
  rw [covector_remark_eq L p]
  simp only [complementarySymbol, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  module

/-- Changing the scalar quadratic coefficients and the two
complementary generators by the same covector basis change preserves
the characteristic injectivity test. -/
theorem characteristic_injective_remarked_coefficients_iff
    (L : PassiveCovector ≃ₗ[ℂ] PassiveCovector) (a b c : ℂ) (C₁ C₂ : V →ₗ[ℂ] W) :
    let u := L (1,0)
    let v := L (0,1)
    CharacteristicInjective
      (passiveQuadratic (passiveQuadratic a b c u)
        (a*u.1*v.1+b*(u.1*v.2+u.2*v.1)+c*u.2*v.2) (passiveQuadratic a b c v))
      (complementarySymbol (complementarySymbol C₁ C₂ u) (complementarySymbol C₁ C₂ v)) ↔
      CharacteristicInjective (passiveQuadratic a b c) (complementarySymbol C₁ C₂) := by
  dsimp only
  rw [funext (passiveQuadratic_remark L a b c), funext (complementarySymbol_remark L C₁ C₂)]
  exact characteristic_injective_remark_iff L _ _

end PeriodicAcoustic.PassiveJet
