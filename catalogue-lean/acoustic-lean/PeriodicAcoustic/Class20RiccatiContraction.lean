import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NoncommRing

/-! The quantitative small correction in the periodic Riccati
construction. The analytic inverse is supplied as a bounded operator
on the Banach algebra of coefficients. -/

noncomputable section

open Metric Set
open scoped NNReal Topology

namespace PeriodicAcoustic.Class20

variable {B : Type*} [NormedRing B] [NormedSpace ℝ B]

def riccatiCorrectionMap (T : B →L[ℝ] B) (h : ℝ) (v' : B) (w : B) : B :=
  T (w * w - h • v')

omit [NormedSpace ℝ B] in
private theorem norm_square_sub_square_le (x y : B) :
    ‖x*x - y*y‖ ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have h : x*x - y*y = x * (x-y) + (x-y) * y := by noncomm_ring
  rw [h]
  calc
    _ ≤ ‖x * (x-y)‖ + ‖(x-y) * y‖ := norm_add_le _ _
    _ ≤ ‖x‖ * ‖x-y‖ + ‖x-y‖ * ‖y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

/-- The inverse of the linearized Riccati equation, with norm at most
`K`, produces the unique correction in the ball of radius `2 K M h`.
The inverse construction itself is an explicit hypothesis here. -/
theorem existsUnique_riccatiCorrection [CompleteSpace B]
    (T : B →L[ℝ] B) (v' : B) (K M h : ℝ)
    (hK : 0 < K) (hM : 0 < M) (hh : 0 < h)
    (hT : ‖T‖ ≤ K) (hV : ‖v'‖ ≤ M) (hSmall : 8 * K^2 * M * h ≤ 1) :
    ∃! w : B, ‖w‖ ≤ 2*K*M*h ∧ riccatiCorrectionMap T h v' w = w := by
  let R := 2*K*M*h
  let f := riccatiCorrectionMap T h v'
  let s := closedBall (0 : B) R
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hKR : K * R ≤ 1/4 := by dsimp only [R]; nlinarith only [hSmall]
  have hBound (x : B) : ‖T x‖ ≤ K * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hBall (x : B) : x ∈ s ↔ ‖x‖ ≤ R := by
    simp only [s, mem_closedBall, dist_zero_right]
  have hMap : MapsTo f s s := by
    intro x hx
    have hX := (hBall x).mp hx
    have hSq : ‖x*x‖ ≤ R^2 :=
      (norm_mul_le _ _).trans (by rw [pow_two]; exact mul_le_mul hX hX (norm_nonneg _) hR)
    have hVh : ‖h • v'‖ ≤ h*M := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hV hh.le
    apply (hBall _).mpr
    calc
      ‖f x‖ ≤ K * ‖x*x - h • v'‖ := hBound _
      _ ≤ K * (R^2 + h*M) := (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hK.le).trans
        (mul_le_mul_of_nonneg_left (add_le_add hSq hVh) hK.le)
      _ = (K*R)*R + R/2 := by dsimp only [R]; ring
      _ ≤ (1/4 : ℝ)*R + R/2 := add_le_add (mul_le_mul_of_nonneg_right hKR hR) le_rfl
      _ ≤ R := by linarith only [hR]
  have hLip (x y : B) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖f x - f y‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
    have he : f x - f y = T (x*x - y*y) := by
      simp only [f, riccatiCorrectionMap, ← map_sub, sub_sub_sub_cancel_right]
    rw [he]
    calc
      _ ≤ K * ‖x*x-y*y‖ := hBound _
      _ ≤ K * ((‖x‖ + ‖y‖) * ‖x-y‖) :=
        mul_le_mul_of_nonneg_left (norm_square_sub_square_le x y) hK.le
      _ ≤ K * ((R+R)*‖x-y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add hx hy) (norm_nonneg _)) hK.le
      _ = (2*(K*R))*‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hKR]) (norm_nonneg _)
  have hCtr : ContractingWith (1/2 : ℝ≥0) (hMap.restrict f s s) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ ((↑(1/2 : ℝ≥0)) : ℝ) * dist x.val y.val
    simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      hLip x.val y.val ((hBall _).mp x.property) ((hBall _).mp y.property)
  have hComplete : IsComplete s := isClosed_closedBall.isComplete
  have hZero : (0 : B) ∈ s := (hBall 0).mpr (by simpa only [norm_zero] using hR)
  obtain ⟨w,hw,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' hComplete hMap hCtr hZero (edist_ne_top _ _)
  have hw' := (hBall w).mp hw
  refine ⟨w, ⟨hw',hfix⟩, ?_⟩
  intro z hz
  have hDist := hLip z w hz.1 hw'
  have hz' : f z = z := hz.2
  change f w = w at hfix
  rw [hz',hfix] at hDist
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [hDist]) (norm_nonneg _)))

end PeriodicAcoustic.Class20
