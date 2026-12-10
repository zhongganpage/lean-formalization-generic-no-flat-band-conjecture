import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.ThomasDiagonal
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A Thomas phase for every constant symmetric elliptic principal matrix.
Choosing the imaginary direction d with B d = e₁ makes all transverse
frequencies drop out of the imaginary part of the dispersion relation. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic

/-- The dual direction exists for every real symmetric, uniformly positive
principal tensor, with arbitrary constant entries. -/
theorem constantThomasDirection_exists (B : Fin 3 → Fin 3 → ℝ) (hB)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic (constantTensor B hB).field a) :
    ∃ d : Phase, ∀ i, (∑ j, B i j * d j) = if i = 0 then 1 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := B
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hMv (i : Fin 3) : ∑ j, B i j * v j = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    have he := hell 0 v
    simp only [constantTensor_field] at he
    have hform : (∑ i, ∑ j, B i j * (v i * v j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      calc
        _ = v i * (∑ j, B i j * v j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hMv, mul_zero]
    rw [hform] at he
    have hsum : (∑ i, v i^2) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right he ha) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    change v = 0
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hsum i
      (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hi
  obtain ⟨d, hd⟩ := LinearMap.injective_iff_surjective.mp hinj
    (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)
  exact ⟨d, fun i => congrFun hd i⟩

/-- The real phase is πe₁; the imaginary phase is τd. -/
def constantThomasPhase (d : Phase) (τ : ℝ) (i : Fin 3) : ℂ :=
  ⟨if i = 0 then Real.pi else 0, τ * d i⟩

/-- Holomorphic constant-coefficient symbol, including every mixed entry. -/
def complexConstantSymbol (B : Fin 3 → Fin 3 → ℝ) (z : Fin 3 → ℂ) (n : Index) : ℂ :=
  ∑ i, ∑ j, complexMomentum z n i * (B i j : ℂ) * complexMomentum z n j

/-- The imaginary part is independent of the two transverse frequencies. -/
theorem constantThomas_symbol_im (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (d : Phase) (hd : ∀ i, (∑ j, B i j * d j) = if i = 0 then 1 else 0)
    (τ E : ℝ) (n : Index) :
    (complexConstantSymbol B (constantThomasPhase d τ) n - (E : ℂ)).im =
      2 * Real.pi * τ * (2 * (n 0 : ℝ) + 1) := by
  let p (i : Fin 3) := 2 * Real.pi * (n i : ℝ) + if i = 0 then Real.pi else 0
  let Z (i : Fin 3) := complexMomentum (constantThomasPhase d τ) n i
  have ht (i j : Fin 3) : (Z i * (B i j : ℂ) * Z j).im =
      τ * (p i * (B i j * d j)) + τ * (p j * (B j i * d i)) := by
    rw [← hB i j]
    simp only [Z, complexMomentum, constantThomasPhase, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.add_im, Complex.add_re, p]
    ring
  have hsum : (∑ i, ∑ j, p i * (B i j * d j)) = p 0 := by
    simp_rw [← Finset.mul_sum, hd]
    simp [mul_ite]
  have hswap : (∑ i, ∑ j, p j * (B j i * d i)) = p 0 := by
    rw [Finset.sum_comm]
    exact hsum
  have hscaled (f : Fin 3 → Fin 3 → ℝ) :
      (∑ i, ∑ j, τ * f i j) = τ * ∑ i, ∑ j, f i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  change ((∑ i, ∑ j, Z i * (B i j : ℂ) * Z j) - (E : ℂ)).im = _
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_sum, ht,
    Finset.sum_add_distrib]
  rw [hscaled, hscaled, hsum, hswap]
  simp only [p, ite_true]
  ring

/-- Sharp uniform lower bound furnished by the odd first Fourier momentum. -/
theorem constantThomas_symbol_lower (B : Fin 3 → Fin 3 → ℝ) (hB : ∀ i j, B i j = B j i)
    (d : Phase) (hd : ∀ i, (∑ j, B i j * d j) = if i = 0 then 1 else 0)
    (τ E : ℝ) (n : Index) :
    2 * Real.pi * |τ| ≤ ‖complexConstantSymbol B (constantThomasPhase d τ) n - (E : ℂ)‖ := by
  have hold : (1 : ℤ) ≤ |2 * n 0 + 1| := by
    have hn : 2 * n 0 + 1 ≠ 0 := by omega
    have hh := abs_pos.mpr hn
    omega
  have hodd : (1 : ℝ) ≤ |2 * (n 0 : ℝ) + 1| := by exact_mod_cast hold
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [constantThomas_symbol_im B hB d hd, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hodd (show 0 ≤ 2 * Real.pi * |τ| by positivity))

/-- The lower bound uniform in both the real energy and the lattice mode is
attained: take the zero mode and subtract its real part. -/
theorem constantThomas_symbol_lower_attained (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ i j, B i j = B j i) (d : Phase)
    (hd : ∀ i, (∑ j, B i j * d j) = if i = 0 then 1 else 0) (τ : ℝ) :
    ∃ E : ℝ, ‖complexConstantSymbol B (constantThomasPhase d τ) 0 - (E : ℂ)‖ =
      2 * Real.pi * |τ| := by
  let w := complexConstantSymbol B (constantThomasPhase d τ) 0
  refine ⟨w.re, ?_⟩
  change ‖w - (w.re : ℂ)‖ = _
  have hw : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have him : w.im = 2 * Real.pi * τ := by
    simpa only [w, Complex.ofReal_zero, sub_zero, Pi.zero_apply, Int.cast_zero,
      mul_zero, zero_add, mul_one] using constantThomas_symbol_im B hB d hd τ 0 0
  rw [hw, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, him,
    abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]

end PeriodicAcoustic
