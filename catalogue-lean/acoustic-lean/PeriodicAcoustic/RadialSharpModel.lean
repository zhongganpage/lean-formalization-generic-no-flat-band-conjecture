import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-! The finite Hermitian models with a companion level of any odd vanishing order. -/

noncomputable section

open scoped InnerProductSpace

namespace PeriodicAcoustic.Remark154

section Model

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def outer (v w : H) : H →ₗ[ℂ] H where
  toFun x := inner ℂ w x • v
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by rw [inner_smul_right, mul_smul]; rfl

/-- For `m ≥ 1` the moving radial companion has order `2m + 1`. -/
def sharpCompanionBlock (m : ℕ) (r : ℝ) (v y : H) : H →ₗ[ℂ] H :=
  (-(r : ℂ)^m) • (outer y v + outer v y) - (r : ℂ)^(2*m+1) • outer v v

def sharpCrossingModel (m : ℕ) (r : ℝ) (v y : H) : (ℂ × H) →ₗ[ℂ] (ℂ × H) where
  toFun x := ((r : ℂ)*x.1 + inner ℂ y x.2, x.1 • y + sharpCompanionBlock m r v y x.2)
  map_add' x w := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, inner_add_right]; ring
    · simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
  map_smul' c x := by
    apply Prod.ext
    · change (r : ℂ) * (c * x.1) + inner ℂ y (c • x.2) =
        c * ((r : ℂ) * x.1 + inner ℂ y x.2)
      rw [inner_smul_right]
      ring
    · change (c * x.1) • y + sharpCompanionBlock m r v y (c • x.2) =
        c • (x.1 • y + sharpCompanionBlock m r v y x.2)
      rw [mul_smul, map_smul, smul_add]

theorem sharpCrossingModel_kernel_vector (m : ℕ) (r : ℝ) (v y w : H)
    (hw : inner ℂ (y + (r : ℂ)^(m+1) • v) w = 0) :
    sharpCrossingModel m r v y ((r : ℂ)^m * inner ℂ v w, w) = 0 := by
  have hd : inner ℂ y w + (r : ℂ)^(m+1) * inner ℂ v w = 0 := by
    rw [inner_add_left, inner_smul_left, map_pow, Complex.conj_ofReal] at hw
    exact hw
  apply Prod.ext
  · change (r : ℂ)*((r : ℂ)^m * inner ℂ v w) + inner ℂ y w = 0
    rw [pow_succ] at hd
    linear_combination hd
  · change ((r : ℂ)^m * inner ℂ v w) • y + sharpCompanionBlock m r v y w = 0
    simp only [sharpCompanionBlock, outer, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hpow : (r : ℂ)^(2*m+1) = (r : ℂ)^m * (r : ℂ)^(m+1) := by rw [← pow_add]; congr 1; omega
    rw [hpow]
    calc
      _ = (-(r : ℂ)^m * (inner ℂ y w + (r : ℂ)^(m+1) * inner ℂ v w)) • v := by module
      _ = 0 := by rw [hd, mul_zero, zero_smul]

theorem sharpCrossingModel_moving_radial (m : ℕ) (r : ℝ) (v : H) (hv : ‖v‖ = 1) :
    sharpCrossingModel m r v 0 (0, v) = (-(r : ℂ)^(2*m+1)) • (0, v) := by
  apply Prod.ext
  · simp [sharpCrossingModel]
  · simp [sharpCrossingModel, sharpCompanionBlock, outer, hv, neg_smul]

theorem sharpCrossingModel_fixed_radial (m : ℕ) (r : ℝ) (v w : H) (hw : inner ℂ v w = 0) :
    sharpCrossingModel m r v 0 (0, w) = 0 := by
  have h := sharpCrossingModel_kernel_vector m r v 0 w (by
    simp only [zero_add, inner_smul_left, hw, mul_zero])
  simpa only [hw, mul_zero] using h

end Model


end PeriodicAcoustic.Remark154
