import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite shifted commutator costs one momentum derivative and one
Fourier shift moment. The difference cancels the inverse semiclassical
scale before the coefficient norms are summed. -/

noncomputable section

open scoped BigOperators

namespace PeriodicAcoustic.Class24

variable {Γ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shiftedCommutatorPair (h : ℝ) (shift : Γ → E) (A B : E → Γ → ℂ) (z : E) (p q : Γ) : ℂ :=
  (A z p*B (z-h • shift p) q-B z q*A (z-h • shift q) p)/(h : ℂ)

theorem norm_shiftedCommutatorPair_le
    (h : ℝ) (hh : 0 < h) (shift : Γ → E) (A B : E → Γ → ℂ) (z : E) (p q : Γ)
    (a b aDeriv bDeriv : ℝ)
    (hA : ‖A z p‖ ≤ a) (hB : ‖B z q‖ ≤ b)
    (hAShift : ‖A (z-h • shift q) p-A z p‖ ≤ h*aDeriv*‖shift q‖)
    (hBShift : ‖B (z-h • shift p) q-B z q‖ ≤ h*bDeriv*‖shift p‖) :
    ‖shiftedCommutatorPair h shift A B z p q‖ ≤
      a*bDeriv*‖shift p‖+b*aDeriv*‖shift q‖ := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  unfold shiftedCommutatorPair
  rw [show A z p*B (z-h • shift p) q-B z q*A (z-h • shift q) p =
      A z p*(B (z-h • shift p) q-B z q)-B z q*(A (z-h • shift q) p-A z p) by ring,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  apply (div_le_iff₀ hh).mpr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul hA hBShift (norm_nonneg _) ha)
    (mul_le_mul hB hAShift (norm_nonneg _) hb)).trans_eq (by ring)

variable [NormedAddCommGroup Γ]

open scoped Classical in
def finiteShiftedCommutator (S T : Finset Γ) (h : ℝ) (shift : Γ → E)
    (A B : E → Γ → ℂ) (z : E) (g : Γ) : ℂ :=
  ∑ p ∈ S, ∑ q ∈ T, if p+q = g then shiftedCommutatorPair h shift A B z p q else 0

theorem sum_weighted_norm_finiteShiftedCommutator_le
    (S T V : Finset Γ) (h C w : ℝ) (hh : 0 < h) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (shift : Γ → E) (hShift : ∀ p, ‖shift p‖ ≤ C*‖p‖)
    (A B : E → Γ → ℂ) (z : E) (a b aD bD : Γ → ℝ)
    (hA : ∀ p ∈ S, ‖A z p‖ ≤ a p) (hB : ∀ q ∈ T, ‖B z q‖ ≤ b q)
    (haD : ∀ p ∈ S, 0 ≤ aD p) (hbD : ∀ q ∈ T, 0 ≤ bD q)
    (hAShift : ∀ p ∈ S, ∀ q ∈ T, ‖A (z-h • shift q) p-A z p‖ ≤ h*aD p*‖shift q‖)
    (hBShift : ∀ p ∈ S, ∀ q ∈ T, ‖B (z-h • shift p) q-B z q‖ ≤ h*bD q*‖shift p‖) :
    ∑ g ∈ V, Real.exp (w*‖g‖)*‖finiteShiftedCommutator S T h shift A B z g‖ ≤
      C*((∑ p ∈ S, Real.exp (w*‖p‖)*a p*‖p‖)*(∑ q ∈ T, Real.exp (w*‖q‖)*bD q) +
        (∑ p ∈ S, Real.exp (w*‖p‖)*aD p)*(∑ q ∈ T, Real.exp (w*‖q‖)*b q*‖q‖)) := by
  classical
  let e (p : Γ) := Real.exp (w*‖p‖)
  let c (p q : Γ) := C*(e p*a p*‖p‖*(e q*bD q) + e p*aD p*(e q*b q*‖q‖))
  have ha (p : Γ) (hp : p ∈ S) : 0 ≤ a p := (norm_nonneg _).trans (hA p hp)
  have hb (q : Γ) (hq : q ∈ T) : 0 ≤ b q := (norm_nonneg _).trans (hB q hq)
  have hc (p : Γ) (hp : p ∈ S) (q : Γ) (hq : q ∈ T) : 0 ≤ c p q := by
    have hpa := ha p hp
    have hqb := hb q hq
    have hpaD := haD p hp
    have hqbD := hbD q hq
    dsimp only [c,e]
    positivity
  have hPoint (g : Γ) : e g*‖finiteShiftedCommutator S T h shift A B z g‖ ≤
      ∑ p ∈ S, ∑ q ∈ T, if p+q = g then c p q else 0 := by
    unfold finiteShiftedCommutator
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hEq : p+q = g
    · subst g
      rw [ite_eq_left rfl,ite_eq_left rfl]
      have hPair := norm_shiftedCommutatorPair_le h hh shift A B z p q
        (a p) (b q) (aD p) (bD q) (hA p hp) (hB q hq)
        (hAShift p hp q hq) (hBShift p hp q hq)
      have hExp : e (p+q) ≤ e p*e q := by
        dsimp only [e]
        rw [← Real.exp_add,Real.exp_le_exp,← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
      have hSum : 0 ≤ a p*bD q*‖shift p‖+b q*aD p*‖shift q‖ :=
        add_nonneg (mul_nonneg (mul_nonneg (ha p hp) (hbD q hq)) (norm_nonneg _))
          (mul_nonneg (mul_nonneg (hb q hq) (haD p hp)) (norm_nonneg _))
      refine (mul_le_mul hExp hPair (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).trans ?_
      calc
        _ ≤ e p*e q*(a p*bD q*(C*‖p‖)+b q*aD p*(C*‖q‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (hShift p) (mul_nonneg (ha p hp) (hbD q hq)))
              (mul_le_mul_of_nonneg_left (hShift q) (mul_nonneg (hb q hq) (haD p hp))))
            (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
        _ = _ := by dsimp only [c]; ring
    · simp only [ite_eq_right hEq,norm_zero,mul_zero,le_refl]
  calc
    _ ≤ ∑ g ∈ V, ∑ p ∈ S, ∑ q ∈ T, if p+q = g then c p q else 0 :=
      Finset.sum_le_sum fun g _ => hPoint g
    _ = ∑ p ∈ S, ∑ q ∈ T, ∑ g ∈ V, if p+q = g then c p q else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ S, ∑ q ∈ T, c p q := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.sum_ite_eq]
      split
      · exact le_rfl
      · exact hc p hp q hq
    _ = C*(∑ p ∈ S, ∑ q ∈ T, (e p*a p*‖p‖*(e q*bD q) + e p*aD p*(e q*b q*‖q‖))) := by
      simp only [c,Finset.mul_sum]
    _ = _ := by
      congr 1
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,e]

end PeriodicAcoustic.Class24
