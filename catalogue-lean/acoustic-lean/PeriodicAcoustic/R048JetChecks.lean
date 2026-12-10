import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The two finite-jet tests for the constrained passive equations. -/

namespace PeriodicAcoustic.PassiveJet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A characteristic root in each of two distinct directions separates the
homogeneous second-derivative triple. -/
theorem characteristic_second_jet_zero
    (G₁₁ G₁₂ G₂₂ lp lm : ℂ) (hG : G₁₁ ≠ 0) (hRoots : lp ≠ lm)
    (hp : G₁₁ * lp ^ 2 + 2 * G₁₂ * lp + G₂₂ = 0)
    (hm : G₁₁ * lm ^ 2 + 2 * G₁₂ * lm + G₂₂ = 0)
    (C₁ C₂ : V →ₗ[ℂ] W) (hinjp : Function.Injective (lp • C₁ + C₂))
    (hinjm : Function.Injective (lm • C₁ + C₂))
    (X Y Z : V) (hEll : G₁₁ • X + (2 * G₁₂) • Y + G₂₂ • Z = 0)
    (h₁ : C₁ X + C₂ Y = 0) (h₂ : C₁ Y + C₂ Z = 0) : X = 0 ∧ Y = 0 ∧ Z = 0 := by
  let a := (lp - lm)⁻¹ • (Y - lm • Z)
  let b := Z - a
  let X' := lp ^ 2 • a + lm ^ 2 • b
  have hZ : a + b = Z := by dsimp only [b]; abel
  have hY : lp • a + lm • b = Y := by
    calc
      _ = (lp - lm) • a + lm • Z := by dsimp only [b]; module
      _ = Y := by dsimp only [a]; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hRoots), one_smul]; abel
  have hSpecial : G₁₁ • X' + (2 * G₁₂) • Y + G₂₂ • Z = 0 := by
    rw [← hY, ← hZ]
    calc
      _ = (G₁₁ * lp ^ 2 + 2 * G₁₂ * lp + G₂₂) • a +
          (G₁₁ * lm ^ 2 + 2 * G₁₂ * lm + G₂₂) • b := by dsimp only [X']; module
      _ = 0 := by simp only [hp, hm, zero_smul, add_zero]
  have hX : X = X' := by
    have h := hEll.trans hSpecial.symm
    exact (smul_right_injective V hG) ((add_right_cancel (add_right_cancel h)))
  let A := (lp • C₁ + C₂) a
  let B := (lm • C₁ + C₂) b
  have hSum : A + B = 0 := by
    rw [← hY, ← hZ] at h₂
    dsimp only [A, B]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul] at h₂ ⊢
    convert h₂ using 1
    abel
  have hWeighted : lp • A + lm • B = 0 := by
    rw [hX, ← hY] at h₁
    dsimp only [A, B, X'] at *
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul] at h₁ ⊢
    convert h₁ using 1
    module
  have hA : A = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hRoots)
    calc
      (lp - lm) • A = (lp • A + lm • B) - lm • (A + B) := by module
      _ = 0 := by simp only [hWeighted, hSum, smul_zero, sub_zero]
  have hB : B = 0 := by simpa only [hA, zero_add] using hSum
  have ha : a = 0 := hinjp (by simpa only [map_zero] using hA)
  have hb : b = 0 := hinjm (by simpa only [map_zero] using hB)
  exact ⟨by simpa only [X', ha, hb, smul_zero, add_zero] using hX,
    by simpa only [ha, hb, smul_zero, add_zero] using hY.symm,
    by simpa only [ha, hb, add_zero] using hZ.symm⟩

/-- For a possibly singular second-order coefficient, applying a projection
with kernel equal to its range kills that coefficient exactly. The additional
equation on the projected first-order coefficient then determines the jet. -/
theorem projected_second_jet_zero (P₂ P₁ : Module.End ℂ V) (J : V →ₗ[ℂ] W)
    (hJ : LinearMap.ker J = LinearMap.range P₂)
    (hStack : Function.Injective (P₂.prod (J.comp P₁)))
    (z : V) (h₂ : P₂ z = 0) (h₁ : J (P₁ z) = 0) :
    J.comp P₂ = 0 ∧ z = 0 := by
  refine ⟨?_, hStack ?_⟩
  · ext v
    change J (P₂ v) = 0
    exact LinearMap.mem_ker.mp (hJ ▸ LinearMap.mem_range_self P₂ v)
  · change (P₂ z, J (P₁ z)) = (P₂ 0, J (P₁ 0))
    simp only [h₂, h₁, map_zero]

/-- The substituted coefficient of the second passive derivative is the
displayed polynomial in the first-order transfer map. -/
theorem eliminated_second_jet_coefficient
    (G₁₁ G₁₂ G₂₂ : ℂ) (M : Module.End ℂ V) (Z W₁ W₂ : V) :
    G₁₁ • (M (M Z) + W₁) + (2 * G₁₂) • (M Z + W₂) + G₂₂ • Z =
      (G₁₁ • M ^ 2 + (2 * G₁₂) • M + G₂₂ • (1 : Module.End ℂ V)) Z +
        G₁₁ • W₁ + (2 * G₁₂) • W₂ := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply,
    Module.End.one_apply, smul_add]
  abel

/-- Injective evaluation on the two first derivatives and the value yields
the dimension bound for the first jet. -/
theorem finrank_le_three_times_of_jet_injective {S : Type*} [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ V] (eval : S →ₗ[ℂ] V × V × V) (h : Function.Injective eval) :
    Module.finrank ℂ S ≤ 3 * Module.finrank ℂ V := by
  have h' := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_prod, Module.finrank_prod] at h'
  omega

/-- Injective evaluation on the retained derivative and value yields the
dimension bound for the reduced data. -/
theorem finrank_le_two_times_of_jet_injective {S : Type*} [AddCommGroup S] [Module ℂ S]
    [FiniteDimensional ℂ V] (eval : S →ₗ[ℂ] V × V) (h : Function.Injective eval) :
    Module.finrank ℂ S ≤ 2 * Module.finrank ℂ V := by
  simpa only [Module.finrank_prod, two_mul] using LinearMap.finrank_le_finrank_of_injective h

end PeriodicAcoustic.PassiveJet

