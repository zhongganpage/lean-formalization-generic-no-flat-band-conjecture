import PeriodicAcoustic.Class70StretchedPrincipal
import PeriodicAcoustic.AffineCollisionContinuation

/-! Real ellipticity persists under finite entrywise error after the
physical diagonal stretch. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators

namespace PeriodicAcoustic.Class70

def stretchedTensorField (d : ℝ) (A : Field) : Field :=
  fun x i j => (transverseStretch d * Matrix.of (A x) * transverseStretch d) i j

/-- A dimension-three coefficient error of size ε costs at most 3ε
before stretching. The physical ellipticity floor is then multiplied by d². -/
theorem realElliptic_stretchedTensorField_of_entry_bound
    (B U : Field) (d b ε : ℝ) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hε : 0 ≤ ε) (hMargin : 0 ≤ b-3*ε) (hB : RealElliptic B b)
    (hU : ∀ x i j, |U x i j| ≤ ε) :
    RealElliptic (stretchedTensorField d (fun x i j => B x i j+U x i j)) ((b-3*ε)*d^2) := by
  intro x z
  let S : Fin 3 → ℝ := Fin.cases 1 (fun _ : Fin 2 => d)
  let v := fun i => S i*z i
  have hScale (i : Fin 3) : d^2*z i^2 ≤ v i^2 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change d^2*z 0^2 ≤ (1*z 0)^2
      have hD := pow_le_pow_left₀ hd hd₁ 2
      simpa only [one_mul,one_pow] using mul_le_mul_of_nonneg_right hD (sq_nonneg (z 0))
    · change d^2*z j.succ^2 ≤ (d*z j.succ)^2
      rw [mul_pow]
  have hMass : d^2*(∑ i, z i^2) ≤ ∑ i, v i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hScale i)
  have hError : -(3*ε)*(∑ i, v i^2) ≤ ∑ i, ∑ j, U x i j*(v i*v j) := by
    have h := (neg_le_abs (∑ i, ∑ j, U x i j*(v i*v j))).trans
      (quadratic_abs_le_of_entry_bound U ε hε hU x v)
    linarith only [h]
  have hEval (i j : Fin 3) :
      stretchedTensorField d (fun x i j => B x i j+U x i j) x i j*(z i*z j) =
        B x i j*(v i*v j)+U x i j*(v i*v j) := by
    simp only [stretchedTensorField,transverseStretch,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.of_apply,v,S]
    ring
  have hQ : ((b-3*ε)*(∑ i, v i^2)) ≤
      ∑ i, ∑ j, stretchedTensorField d (fun x i j => B x i j+U x i j) x i j*(z i*z j) := by
    simp only [hEval,Finset.sum_add_distrib]
    linarith only [hB x v,hError]
  exact (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMass hMargin :
    (b-3*ε)*d^2*(∑ i, z i^2) ≤ (b-3*ε)*(∑ i, v i^2)).trans hQ

/-- The original layered family stays positive at weak transverse
conductivity, with a common explicit ellipticity reserve. -/
theorem realElliptic_stretchedLayeredMatchedField_of_small_error
    (α : Cell → ℝ) (a : UnitAddCircle → ℝ)
    (v : UnitAddCircle → Fin 2 → ℝ) (G : UnitAddCircle → Fin 2 → Fin 2 → ℝ)
    (d ν ε m A b : ℝ) (R : Field) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hν : 0 ≤ ν) (hε : 0 ≤ ε) (hm : 0 < m) (hb : 0 < b)
    (hα : ∀ x, m ≤ α x) (ha : ∀ t, 0 < a t) (hA : ∀ t, a t ≤ A)
    (hB : RealElliptic (fun x => layeredBlock (a (x 0)) (v (x 0)) (G (x 0))) b)
    (hR : ∀ x i j, |R x i j| ≤ ε)
    (hSmall : ν+ε ≤ ((m/A)*b/6)*d) :
    RealElliptic (stretchedLayeredMatchedField α a v G d ν R) (((m/A)*b/2)*d^2) := by
  let q := fun x => (α x+ν)/a (x 0)
  let B : Field := fun x i j => q x*layeredBlock (a (x 0)) (v (x 0)) (G (x 0)) i j
  let U : Field := fun x i j => R x i j-(if i = 0 ∧ j = 0 then ν else 0)
  let b₀ := (m/A)*b
  have hApos : 0 < A := (ha 0).trans_le (hA 0)
  have hq (x : Cell) : m/A ≤ q x := by
    change m/A ≤ (α x+ν)/a (x 0)
    calc
      _ ≤ m/a (x 0) := div_le_div_of_nonneg_left hm.le (ha _) (hA _)
      _ ≤ _ := div_le_div_of_nonneg_right ((hα x).trans (le_add_of_nonneg_right hν)) (ha _).le
  have hB₀ : RealElliptic B b₀ := by
    intro x z
    change ((m/A)*b)*(∑ i, z i^2) ≤ ∑ i, ∑ j, (q x*_) * (z i*z j)
    have hqpos : 0 ≤ q x := (div_nonneg hm.le hApos.le).trans (hq x)
    have h := mul_le_mul_of_nonneg_left (hB x z) hqpos
    have hMass : 0 ≤ ∑ i, z i^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hq' := mul_le_mul_of_nonneg_right (hq x) (mul_nonneg hb.le hMass)
    simp only [mul_assoc,← Finset.mul_sum]
    nlinarith only [h,hq']
  have hU (x : Cell) (i j : Fin 3) : |U x i j| ≤ ν+ε := by
    change |R x i j-(if i = 0 ∧ j = 0 then ν else 0)| ≤ ν+ε
    have ht : |(if i = 0 ∧ j = 0 then ν else 0)| ≤ ν := by
      split <;> simp [abs_of_nonneg hν,hν]
    calc
      _ ≤ |R x i j|+|(if i = 0 ∧ j = 0 then ν else 0)| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (R x i j) (if i = 0 ∧ j = 0 then ν else 0)
      _ ≤ ν+ε := by linarith only [hR x i j,ht]
  have hb₀ : 0 < b₀ := mul_pos (div_pos hm hApos) hb
  have hBudget : ν+ε ≤ b₀/6 :=
    hSmall.trans (mul_le_of_le_one_right (by positivity : 0 ≤ b₀/6) hd₁)
  have hMargin : b₀/2 ≤ b₀-3*(ν+ε) := by linarith only [hBudget]
  have hFn : stretchedLayeredMatchedField α a v G d ν R =
      stretchedTensorField d (fun x i j => B x i j+U x i j) := by
    funext x i j
    simp only [stretchedLayeredMatchedField,stretchedTensorField,transverseStretch,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,B,U,q]
    ring
  rw [hFn]
  have hell := realElliptic_stretchedTensorField_of_entry_bound B U d b₀ (ν+ε) hd.le hd₁
    (add_nonneg hν hε) ((by positivity : 0 ≤ b₀/2).trans hMargin) hB₀ hU
  intro x z
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMargin (sq_nonneg d))
    (Finset.sum_nonneg fun i _ => sq_nonneg (z i))).trans (hell x z)

end PeriodicAcoustic.Class70
