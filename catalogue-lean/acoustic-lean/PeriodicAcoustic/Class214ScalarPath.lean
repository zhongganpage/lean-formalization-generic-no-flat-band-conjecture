import PeriodicAcoustic.Class214MeanInvariants
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Scalar path regularity, positivity, and exact reciprocal normalization. -/

noncomputable section

open Set Filter Matrix
open scoped Topology

namespace PeriodicAcoustic.Class214

theorem passiveScale_positive (q : ℕ) {γ s : ℝ} (h : 0 < 1+γ*s) :
    0 < passiveScale q γ s := Real.rpow_pos_of_pos h _

theorem passiveScale_analyticAt (q : ℕ) {γ s : ℝ} (h : 0 < 1+γ*s) :
    AnalyticAt ℝ (passiveScale q γ) s := by
  have hp : AnalyticAt ℝ (fun x : ℝ => 1+γ*x) s :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have he : AnalyticAt ℝ (fun x => Real.exp (Real.log (1+γ*x) * (-(q : ℝ)⁻¹))) s :=
    analyticAt_rexp.comp ((hp.log h).mul analyticAt_const)
  apply he.congr
  filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact (Real.rpow_def_of_pos hx _).symm

theorem inverseTraceSubtraction_analyticAt {a b s : ℝ} (h : a^2+(a+b)*s ≠ 0) :
    AnalyticAt ℝ (inverseTraceSubtraction a b) s := by
  have htop : AnalyticAt ℝ (fun x : ℝ => b^2*x) s := analyticAt_const.mul analyticAt_id
  have hbot : AnalyticAt ℝ (fun x : ℝ => a^2+(a+b)*x) s :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact htop.div hbot h

theorem inverseTraceSubtraction_strictMonoOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (inverseTraceSubtraction a b) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro s hs
    exact (inverseTraceSubtraction_hasDerivAt ha hb hs).continuousAt.continuousWithinAt
  · intro s hs
    have hs' : 0 ≤ s := interior_subset hs
    rw [(inverseTraceSubtraction_hasDerivAt ha hb hs').deriv]
    positivity

theorem inverseTraceSubtraction_tendsto_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (inverseTraceSubtraction a b) atTop (𝓝 (b^2/(a+b))) := by
  have hi : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hd : Tendsto (fun s : ℝ => a^2*s⁻¹+(a+b)) atTop (𝓝 (a+b)) := by
    simpa only [mul_zero,zero_add] using (tendsto_const_nhds.mul hi).add_const (a+b)
  have hh : Tendsto (fun s : ℝ => b^2/(a^2*s⁻¹+(a+b))) atTop (𝓝 (b^2/(a+b))) :=
    tendsto_const_nhds.div hd (add_pos ha hb).ne'
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hs' : 0 < a^2*s⁻¹+(a+b) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hs.le)) (add_pos ha hb)
  have hd' : 0 < a^2+(a+b)*s := add_pos (sq_pos_of_pos ha) (mul_pos (add_pos ha hb) hs)
  change b^2/(a^2*s⁻¹+(a+b)) = inverseTraceSubtraction a b s
  unfold inverseTraceSubtraction
  field_simp

/-- The literal passive scale in the field at original scale one over r
agrees with the factor used in the normalized sign comparison. -/
theorem normalizedPassiveScale_eq_div (q : ℕ) {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    normalizedPassiveScale q γ r = r*passiveScale q γ r⁻¹ := by
  have hd : 0 < r+γ := add_pos hr hγ
  have h : r/(r+γ) = (1+γ*r⁻¹)⁻¹ := by
    have hh : 0 < 1+γ*r⁻¹ := by positivity
    field_simp
  rw [normalizedPassiveScale, passiveScale,h,
    ← Real.rpow_neg_eq_inv_rpow]

/-- Positivity of the exact determinant adjustment factor follows from
positive definiteness of the physical active mean. -/
theorem determinant_path_of_posDef
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (A : Matrix ι ι ℝ) (P : Matrix κ κ ℝ) (v : ι → ℝ)
    (hA : A.PosDef) (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    let γ := v ⬝ᵥ (A⁻¹ *ᵥ v)
    let U := Matrix.replicateCol Unit (s • v)
    let V := Matrix.replicateRow Unit v
    (Matrix.fromBlocks (A+U*V) 0 0 (passiveScale (Fintype.card κ) γ s • P)).det =
      (Matrix.fromBlocks A 0 0 P).det := by
  have hγ : 0 < v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hA.inv.dotProduct_mulVec_pos hv
  exact determinant_path_preserves_determinant A P v (A.isUnit_iff_isUnit_det.mp hA.isUnit)
    s (by positivity)

end PeriodicAcoustic.Class214
