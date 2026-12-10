import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.NoncommRing

/-! Clearing the magnetic connection denominators in the full differential product. -/

noncomputable section

namespace PeriodicAcoustic.Remark030

section DifferentialProduct

variable {R : Type*} [Ring R]

/-- A first-order factor with a left multiplication coefficient. -/
def firstOrder (D : R → R) (g : R) (u : R) : R := D u + g*u

theorem cleared_factor_expansion (Dplus Dminus : R → R)
    (hAdd : ∀ a b, Dminus (a+b) = Dminus a + Dminus b)
    (hMul : ∀ a b, Dminus (a*b) = Dminus a*b + a*Dminus b)
    (q : Rˣ) (hCentral : ∀ a : R, Commute (↑q : R) a) (Nplus Nminus u : R) :
    firstOrder Dminus (((q⁻¹ : Rˣ) : R)*Nminus) ((q : R)^2 * firstOrder Dplus (((q⁻¹ : Rˣ) : R)*Nplus) u) =
      (q : R)^2 * Dminus (Dplus u) +
        (Dminus ((q : R)^2) + (q : R)*Nminus) * Dplus u +
        ((q : R)*Nplus) * Dminus u + (Dminus ((q : R)*Nplus) + Nminus*Nplus) * u := by
  have hinv : ((q⁻¹ : Rˣ) : R)*(q : R) = 1 := q.inv_mul
  have hqinv : (q : R)*((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have hcancelPlus : (q : R)^2 * (((q⁻¹ : Rˣ) : R)*Nplus) = (q : R)*Nplus := by
    rw [pow_two, mul_assoc (q : R) (q : R), ← mul_assoc (q : R) ((q⁻¹ : Rˣ) : R),
      hqinv, one_mul]
  have hcancelMinus : ((q⁻¹ : Rˣ) : R)*Nminus*(q : R)^2 = (q : R)*Nminus := by
    rw [pow_two, ← mul_assoc, mul_assoc ((q⁻¹ : Rˣ) : R), ← (hCentral Nminus).eq,
      ← mul_assoc ((q⁻¹ : Rˣ) : R), hinv, one_mul, ← (hCentral Nminus).eq]
  have hcross : ((q⁻¹ : Rˣ) : R)*Nminus*((q : R)*Nplus) = Nminus*Nplus := by
    rw [← mul_assoc, mul_assoc ((q⁻¹ : Rˣ) : R), ← (hCentral Nminus).eq,
      ← mul_assoc ((q⁻¹ : Rˣ) : R), hinv, one_mul]
  unfold firstOrder
  rw [mul_add, ← mul_assoc ((q : R)^2), hcancelPlus]
  rw [hAdd, hMul _ (Dplus u), hMul _ u, mul_add,
    ← mul_assoc _ ((q : R)^2), hcancelMinus, ← mul_assoc _ ((q : R)*Nplus), hcross]
  noncomm_ring

theorem cleared_factor_coefficients_mem (S : Subring R) (Dminus : R → R)
    (hDeriv : ∀ a ∈ S, Dminus a ∈ S) {q Nplus Nminus : R}
    (hq : q ∈ S) (hplus : Nplus ∈ S) (hminus : Nminus ∈ S) :
    q^2 ∈ S ∧ Dminus (q^2) + q*Nminus ∈ S ∧ q*Nplus ∈ S ∧
      Dminus (q*Nplus) + Nminus*Nplus ∈ S :=
  ⟨S.pow_mem hq 2, S.add_mem (hDeriv _ (S.pow_mem hq 2)) (S.mul_mem hq hminus),
    S.mul_mem hq hplus, S.add_mem (hDeriv _ (S.mul_mem hq hplus)) (S.mul_mem hminus hplus)⟩

end DifferentialProduct

section RealPhase

open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The common composition domain in the real phase. Each element of the
first-order kernel lies in this domain because the other factor accepts zero. -/
theorem realPhase_factor_nonnegative_and_has_kernel
    (Fplus Fminus : H →ₗ.[ℂ] H) (Q : H →ₗ[ℂ] H)
    (hAdj : ∀ {u v : H} {a b : H}, (u,a) ∈ Fplus.graph → (v,b) ∈ Fminus.graph →
      inner ℂ u b = inner ℂ a v)
    (hQ : ∀ a, 0 ≤ (inner ℂ a (Q a)).re)
    (hKer : ∃ u : H, u ≠ 0 ∧ (u,0) ∈ Fplus.graph) :
    (∀ {u a b : H}, (u,a) ∈ Fplus.graph → (Q a,b) ∈ Fminus.graph → 0 ≤ (inner ℂ u b).re) ∧
      (∃ u : H, u ≠ 0 ∧ ∃ a : H, (u,a) ∈ Fplus.graph ∧ (Q a,0) ∈ Fminus.graph) := by
  constructor
  · intro u a b hu hb
    rw [hAdj hu hb]
    exact hQ a
  · obtain ⟨u,hu,h0⟩ := hKer
    refine ⟨u,hu,0,h0,?_⟩
    rw [map_zero]
    exact Fminus.graph.zero_mem

end RealPhase

end PeriodicAcoustic.Remark030
