import PeriodicAcoustic.Class41ShiftedCircleTrialCount
import PeriodicAcoustic.Class41CircleIntegralForm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Exact semiclassical scaling of the counts and uniform regularity
of the scaled potential at the large channel center. -/

noncomputable section

open Function MeasureTheory UnitAddTorus Set
open scoped ContDiff NNReal

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace

/-- Dividing the circle energy and its cutoff by the same positive
factor leaves strict and closed trial multiplicities unchanged. -/
theorem shiftedCircleTrialCount_div_scale {β : ℝ} (κ t E : ℝ) {s : ℝ} (hs : 0 < s)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B) :
    let P := fun z : UnitAddCircle => (V z + t * B z)/s
    let hP : Continuous P := (hV.add (continuous_const.mul hB)).div_const s
    let Q := shiftedCircleQuadratic (β := β) κ t V B hV hB
    let Qs := shiftedCircleQuadratic (β := β) (κ/s) 0 P (fun _ => 0) hP continuous_const
    strictTrialCount Q shiftedCircleMass E = strictTrialCount Qs shiftedCircleMass (E/s) ∧
      closedTrialCount Q shiftedCircleMass E = closedTrialCount Qs shiftedCircleMass (E/s) := by
  dsimp only
  let P := fun z : UnitAddCircle => (V z + t * B z)/s
  let hP : Continuous P := (hV.add (continuous_const.mul hB)).div_const s
  let Q := shiftedCircleQuadratic (β := β) κ t V B hV hB
  let Qs := shiftedCircleQuadratic (β := β) (κ/s) 0 P (fun _ => 0) hP continuous_const
  have hQ (u : ShiftedCircleGraph β) : Qs u = Q u / s := by
    dsimp only [Q, Qs]
    rw [shiftedCircleQuadratic_eq_kinetic_add_integral, shiftedCircleQuadratic_eq_kinetic_add_integral]
    simp only [mul_zero, add_zero]
    have hp : (fun z => P z * ‖shiftedCircleValue β u z‖^2) =
        (fun z => ((V z + t*B z) * ‖shiftedCircleValue β u z‖^2)/s) := by
      funext z
      rw [show P z = (V z + t*B z)/s from rfl, div_mul_eq_mul_div]
    rw [hp, integral_div, div_mul_eq_mul_div, ← add_div]
  constructor
  · apply congrArg trialCount
    funext u
    apply propext
    change Q u < E*shiftedCircleMass u ↔ Qs u < (E/s)*shiftedCircleMass u
    rw [hQ, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hs]
  · apply congrArg trialCount
    funext u
    apply propext
    change Q u ≤ E*shiftedCircleMass u ↔ Qs u ≤ (E/s)*shiftedCircleMass u
    rw [hQ, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs]

/-- A smooth real period-one function has a global Lipschitz constant. -/
theorem exists_lipschitzWith_of_contDiff_periodic_one {V : ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) (hper : Periodic V 1) :
    ∃ K : ℝ≥0, LipschitzWith K V := by
  have hDeriv : Continuous (deriv V) := hV.continuous_deriv (by simp)
  have hPerDeriv : Periodic (deriv V) 1 := fun z => by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hper
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hDeriv.norm.continuousOn
  refine ⟨‖deriv V x‖₊, lipschitzWith_of_nnnorm_deriv_le (hV.differentiable (by simp)) fun z => ?_⟩
  have hz : Int.fract z ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
  have he : deriv V (Int.fract z) = deriv V z := by
    simpa only [Int.fract, mul_one] using hPerDeriv.sub_int_mul_eq (x := z) ⌊z⌋
  change ‖deriv V z‖ ≤ ‖deriv V x‖
  rw [← he]
  exact hxmax hz

/-- Smooth fixed profiles produce uniformly Lipschitz cut potentials
when the size of the channel center is bounded by a multiple of N. -/
theorem exists_uniform_lipschitz_scaledCirclePotential {V B : ℝ → ℝ} {M : ℝ}
    (hVs : ContDiff ℝ ∞ V) (hBs : ContDiff ℝ ∞ B)
    (hVp : Periodic V 1) (hBp : Periodic B 1) (hM : 0 ≤ M) :
    ∃ K : ℝ≥0, ∀ N q : ℝ, 1 ≤ N → |q| ≤ M*N →
      LipschitzWith K (fun x => (V x + q^2*B x)/N^2) := by
  obtain ⟨KV, hV⟩ := exists_lipschitzWith_of_contDiff_periodic_one hVs hVp
  obtain ⟨KB, hB⟩ := exists_lipschitzWith_of_contDiff_periodic_one hBs hBp
  let A : ℝ≥0 := ⟨M^2, sq_nonneg _⟩
  refine ⟨KV+A*KB, fun N q hN hq => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hN2 : 1 ≤ N^2 := one_le_pow₀ hN
  have hVbound := hV.dist_le_mul x y
  have hBbound := hB.dist_le_mul x y
  rw [Real.dist_eq] at hVbound hBbound
  have hqBound : q^2/N^2 ≤ M^2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hNpos), ← mul_pow, ← sq_abs q]
    exact (sq_le_sq₀ (abs_nonneg q) (mul_nonneg hM hNpos.le)).mpr hq
  have hq0 : 0 ≤ q^2/N^2 := by positivity
  have hNinv : 1/N^2 ≤ 1 := by
    exact (div_le_iff₀ (sq_pos_of_pos hNpos)).mpr (by rwa [one_mul])
  have hNinv0 : 0 ≤ 1/N^2 := by positivity
  rw [Real.dist_eq, show (V x + q^2*B x)/N^2 - (V y + q^2*B y)/N^2 =
      (1/N^2)*(V x - V y)+(q^2/N^2)*(B x-B y) by ring]
  calc
    _ ≤ |(1/N^2)*(V x-V y)| + |(q^2/N^2)*(B x-B y)| := abs_add_le _ _
    _ = (1/N^2)*|V x-V y|+(q^2/N^2)*|B x-B y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hNinv0, abs_of_nonneg hq0]
    _ ≤ ((KV : ℝ)*dist x y) + M^2*((KB : ℝ)*dist x y) := by
      exact add_le_add
        ((mul_le_mul_of_nonneg_left hVbound hNinv0).trans
          (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hNinv (mul_nonneg KV.coe_nonneg dist_nonneg)))
        ((mul_le_mul_of_nonneg_left hBbound hq0).trans
          (mul_le_mul_of_nonneg_right hqBound (mul_nonneg KB.coe_nonneg dist_nonneg)))
    _ = _ := by
      change (KV : ℝ)*dist x y + M^2*((KB : ℝ)*dist x y) =
        ((KV : ℝ) + M^2*(KB : ℝ))*dist x y
      ring

end PeriodicAcoustic.Class41