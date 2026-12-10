import PeriodicAcoustic.Class63PhysicalJacobiSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Expansion of the baseline and dominant square into the exact
Jacobi diagonal and adjacent edge form. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic.Class63

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One signed second-harmonic chain with a Dirichlet boundary at
its first axial label. -/
def dominantJacobiSquareForm (x : ℝ) (v : ℕ → H) (U : H →L[ℂ] H) : ℝ :=
  (1/50)*(∑' k : ℕ, 2*(x+k)*‖v k‖^2)+(49/100)*(2*x-1)*‖v 0‖^2+
    ∑' k : ℕ, (49/100)*(2*(x+k)+1)*‖U (v k)+v (k+1)‖^2

theorem dominantJacobiSquareForm_eq (x : ℝ) (hx : (5/4:ℝ) ≤ x) (v : ℕ → H) (U : H →L[ℂ] H)
    (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hDiag : Summable fun k : ℕ => 2*(x+k)*‖v k‖^2) :
    dominantJacobiSquareForm x v U =
      (∑' k : ℕ, 2*(x+k)*‖v k‖^2)+
      (∑' k : ℕ, 2*tailJacobiEdge (x+k)*(inner ℂ (U (v k)) (v (k+1))).re) := by
  let D (k : ℕ) := 2*(x+k)*‖v k‖^2
  let A (k : ℕ) := (2*(x+k)-1)*‖v k‖^2
  let B (k : ℕ) := (2*(x+k)+1)*‖v k‖^2
  let E (k : ℕ) := 2*tailJacobiEdge (x+k)*(inner ℂ (U (v k)) (v (k+1))).re
  have hM : Summable fun k => ‖v k‖^2 := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hDiag
    intro k
    have h : (1:ℝ) ≤ 2*(x+(k:ℝ)) := by linarith only [hx,Nat.cast_nonneg (α := ℝ) k]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖v k‖)
  have hA : Summable A := by
    simpa only [A,sub_mul,one_mul] using hDiag.sub hM
  have hB : Summable B := by
    simpa only [B,add_mul,one_mul] using hDiag.add hM
  have hAs : Summable (fun k : ℕ => A (k+1)) := hA.comp_injective Nat.succ_injective
  have hE : Summable E := by
    apply tailJacobiEdge_summable_of_diagonal hx v _ _ hDiag
    intro k
    exact (Complex.abs_re_le_norm _).trans (by rw [← hU (v k)]; exact norm_inner_le_norm _ _)
  have hExpr (k : ℕ) : (49/100)*(2*(x+k)+1)*‖U (v k)+v (k+1)‖^2 =
      (49/100)*(A (k+1)+B k)+E k := by
    rw [norm_add_sq (𝕜 := ℂ),RCLike.re_eq_complex_re,hU]
    simp only [A,B,E,tailJacobiEdge,Nat.cast_succ]
    ring
  unfold dominantJacobiSquareForm
  rw [mul_assoc (49/100:ℝ) (2*x-1) (‖v 0‖^2)]
  have hA0 : A 0 = (2*x-1)*‖v 0‖^2 := by simp [A]
  rw [← hA0]
  change (1/50)*(∑' k, D k)+(49/100)*A 0+
      (∑' k : ℕ, (49/100)*(2*(x+k)+1)*‖U (v k)+v (k+1)‖^2) =
    (∑' k, D k)+(∑' k, E k)
  simp_rw [hExpr]
  rw [Summable.tsum_add ((hAs.add hB).mul_left _) hE,tsum_mul_left,Summable.tsum_add hAs hB]
  calc
    _ = (1/50)*(∑' k, D k)+(49/100)*((A 0+∑' k : ℕ, A (k+1))+(∑' k, B k))+
        (∑' k, E k) := by ring
    _ = _ := by
      rw [← hA.tsum_eq_zero_add,← Summable.tsum_add hA hB]
      have hAB : (fun k => A k+B k) = (fun k => 2*D k) := by
        funext k
        dsimp [A,B,D]
        ring
      rw [hAB,tsum_mul_left]
      ring

attribute [local instance] circleHaarMeasureSpace

/-- The exact dominant-plus-baseline reserve for the two chains of
either physical exterior side. -/
theorem physicalDominantJacobiSquareForm_ge_boundary (positive : Bool) (u : formGraph 0) :
    (67/50:ℝ)*‖physicalTailChain positive 0 u 0‖^2+(39/20:ℝ)*‖physicalTailChain positive 1 u 0‖^2 ≤
      dominantJacobiSquareForm (5/4) (physicalTailChain positive 0 u)
        (characterL2Mul (dominantTailDirection positive))+
      dominantJacobiSquareForm (7/4) (physicalTailChain positive 1 u)
        (characterL2Mul (dominantTailDirection positive)) := by
  have hd₀ : Summable fun k : ℕ => 2*(5/4+k)*‖physicalTailChain positive 0 u k‖^2 := by
    simpa using physicalTailChain_diagonal_summable positive 0 u
  have hd₁ : Summable fun k : ℕ => 2*(7/4+k)*‖physicalTailChain positive 1 u k‖^2 := by
    convert physicalTailChain_diagonal_summable positive 1 u using 2
    norm_num
  rw [dominantJacobiSquareForm_eq (5/4) le_rfl _ _ (Class38.characterL2Mul_norm_eq _) hd₀,
    dominantJacobiSquareForm_eq (7/4) (by norm_num) _ _ (Class38.characterL2Mul_norm_eq _) hd₁]
  exact tailJacobiInfiniteForms_ge_boundary _ _ _ _ (physicalTailEdgePair_abs_le positive 0 u)
    (physicalTailEdgePair_abs_le positive 1 u) hd₀
    (tailJacobiEdge_summable_of_diagonal le_rfl _ _ (physicalTailEdgePair_abs_le positive 0 u) hd₀) hd₁
    (tailJacobiEdge_summable_of_diagonal (by norm_num) _ _ (physicalTailEdgePair_abs_le positive 1 u) hd₁)

end PeriodicAcoustic.Class63
