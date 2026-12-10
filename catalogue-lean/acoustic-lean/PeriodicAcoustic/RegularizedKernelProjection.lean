import PeriodicAcoustic.CoerciveInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! Strong approximation of a kernel projection by coercive resolvents.
The approximants are continuous in the bounded operator in its operator norm. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace PeriodicAcoustic

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

def kernelPenalty (T : H →L[ℂ] J) (n : ℕ) : H →L[ℂ] H :=
  1 + ((n + 1 : ℕ) : ℂ) • (T.adjoint.comp T)

theorem kernelPenalty_energy (T : H →L[ℂ] J) (n : ℕ) (x : H) :
    (inner ℂ x (kernelPenalty T n x)).re = ‖x‖ ^ 2 + (n + 1 : ℕ) * ‖T x‖ ^ 2 := by
  simp only [kernelPenalty,add_apply,one_apply_eq_self,smul_apply,inner_add_right,
    inner_smul_right,Complex.add_re,← Complex.ofReal_natCast,Complex.re_ofReal_mul]
  exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    (congrArg (fun t : ℝ => (n + 1 : ℕ) * t) (T.apply_norm_sq_eq_inner_adjoint_right x).symm)

theorem kernelPenalty_coercive (T : H →L[ℂ] J) (n : ℕ) : ComplexCoercive (kernelPenalty T n) 1 := by
  intro x
  rw [one_mul,kernelPenalty_energy]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

def regularizedKernel (T : H →L[ℂ] J) (n : ℕ) : H →L[ℂ] H :=
  ((kernelPenalty_coercive T n).equiv zero_lt_one).symm.toContinuousLinearMap

theorem continuous_regularizedKernel (n : ℕ) :
    Continuous (fun T : H →L[ℂ] J => regularizedKernel T n) := by
  let A (T : H →L[ℂ] J) := (kernelPenalty_coercive T n).equiv zero_lt_one
  have he (T : H →L[ℂ] J) : regularizedKernel T n = Ring.inverse (kernelPenalty T n) := by
    change (A T).symm.toContinuousLinearMap = Ring.inverse (A T).toContinuousLinearMap
    rw [ContinuousLinearMap.ringInverse_equiv,ContinuousLinearMap.inverse_equiv]
  have hadj : Continuous (fun T : H →L[ℂ] J => T.adjoint) :=
    (ContinuousLinearMap.adjoint : (H →L[ℂ] J) ≃ₗᵢ⋆[ℂ] (J →L[ℂ] H)).continuous
  have hnormal : Continuous (fun T : H →L[ℂ] J => T.adjoint.comp T) := hadj.clm_comp continuous_id
  have hc : Continuous (fun T : H →L[ℂ] J => kernelPenalty T n) :=
    continuous_const.add (hnormal.const_smul ((n + 1 : ℕ) : ℂ))
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro T
  have hi : ContinuousAt Ring.inverse (kernelPenalty T n) :=
    NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℂ H).symm (A T))
  exact hi.comp (x := T) hc.continuousAt

theorem norm_regularizedKernel_le_one (T : H →L[ℂ] J) (n : ℕ) : ‖regularizedKernel T n‖ ≤ 1 := by
  simpa only [regularizedKernel,inv_one] using (kernelPenalty_coercive T n).norm_inverse_le zero_lt_one

theorem kernelPenalty_regularizedKernel (T : H →L[ℂ] J) (n : ℕ) (x : H) :
    kernelPenalty T n (regularizedKernel T n x) = x :=
  ((kernelPenalty_coercive T n).equiv zero_lt_one).apply_symm_apply x

theorem regularizedKernel_of_mem_ker (T : H →L[ℂ] J) (n : ℕ) {x : H} (hx : x ∈ T.ker) :
    regularizedKernel T n x = x := by
  apply ((kernelPenalty_coercive T n).equiv zero_lt_one).injective
  change kernelPenalty T n (regularizedKernel T n x) = kernelPenalty T n x
  rw [kernelPenalty_regularizedKernel]
  have h : T x = 0 := hx
  simp [kernelPenalty,h]

/-- The factor two comes from completing the square in the coercivity identity. -/
theorem regularizedKernel_adjoint_bound_sharp (T : H →L[ℂ] J) (n : ℕ) (v : J) :
    ‖regularizedKernel T n (T.adjoint v)‖ ≤ ‖v‖ / (2 * Real.sqrt (n + 1 : ℕ)) := by
  let x := regularizedKernel T n (T.adjoint v)
  let b : ℝ := (n + 1 : ℕ)
  have hb : 0 < b := by dsimp [b]; positivity
  have he : ‖x‖^2 + b * ‖T x‖^2 ≤ ‖T x‖ * ‖v‖ := by
    rw [show ‖x‖^2 + b * ‖T x‖^2 = (inner ℂ x (kernelPenalty T n x)).re from
      (kernelPenalty_energy T n x).symm]
    rw [show kernelPenalty T n x = T.adjoint v from kernelPenalty_regularizedKernel T n _,T.adjoint_inner_right]
    exact re_inner_le_norm (𝕜 := ℂ) _ _
  have hsq : 4 * b * ‖x‖^2 ≤ ‖v‖^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hb.le, sq_nonneg (2 * b * ‖T x‖ - ‖v‖)]
  change ‖x‖ ≤ ‖v‖ / (2 * Real.sqrt b)
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hb))).mpr
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hb.le]
  linarith only [hsq]

theorem regularizedKernel_adjoint_bound (T : H →L[ℂ] J) (n : ℕ) (v : J) :
    ‖regularizedKernel T n (T.adjoint v)‖ ≤ ‖v‖ / Real.sqrt (n + 1 : ℕ) := by
  apply (regularizedKernel_adjoint_bound_sharp T n v).trans
  apply div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.mpr (by positivity))
  linarith [Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]

/-- The universal factor (1/2) is attained on the one-dimensional
identity operator at the first regularization parameter. -/
theorem regularizedKernel_adjoint_bound_attained :
    ‖regularizedKernel (1 : ℂ →L[ℂ] ℂ) 0 ((1 : ℂ →L[ℂ] ℂ).adjoint 1)‖ = (1 / 2 : ℝ) := by
  let T : ℂ →L[ℂ] ℂ := 1
  have hz := kernelPenalty_regularizedKernel T 0 1
  have h : regularizedKernel T 0 1 + regularizedKernel T 0 1 = (1 : ℂ) := by
    simpa [kernelPenalty,T,ContinuousLinearMap.adjoint_one] using hz
  have he : regularizedKernel T 0 1 = (2 : ℂ)⁻¹ := by linear_combination h / 2
  change ‖regularizedKernel T 0 (T.adjoint 1)‖ = _
  rw [show T.adjoint 1 = (1 : ℂ) by simp [T,ContinuousLinearMap.adjoint_one],he]
  norm_num

def kernelProjection (T : H →L[ℂ] J) : H →L[ℂ] H :=
  letI : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  T.ker.starProjection

omit [CompleteSpace J] in
theorem kernelProjection_mem (T : H →L[ℂ] J) (x : H) : kernelProjection T x ∈ T.ker := by
  let _ := T.isClosed_ker.completeSpace_coe
  exact (T.ker.orthogonalProjectionOnto x).property

omit [CompleteSpace J] in
theorem kernelProjection_of_mem (T : H →L[ℂ] J) {x : H} (hx : x ∈ T.ker) : kernelProjection T x = x := by
  let _ := T.isClosed_ker.completeSpace_coe
  exact T.ker.starProjection_eq_self_iff.mpr hx

omit [CompleteSpace J] in
theorem norm_kernelProjection_apply_le (T : H →L[ℂ] J) (x : H) : ‖kernelProjection T x‖ ≤ ‖x‖ := by
  let _ := T.isClosed_ker.completeSpace_coe
  exact T.ker.norm_starProjection_apply_le x

theorem tendsto_regularizedKernel (T : H →L[ℂ] J) (x : H) :
    Tendsto (fun n => regularizedKernel T n x) atTop (𝓝 (kernelProjection T x)) := by
  let _ := T.isClosed_ker.completeSpace_coe
  let y := x - kernelProjection T x
  have hy : y ∈ closure (T.adjoint.range : Set H) := by
    rw [← Submodule.topologicalClosure_coe,← T.orthogonal_ker]
    exact T.ker.sub_starProjection_mem_orthogonal x
  have hequi := LipschitzWith.uniformEquicontinuous (fun n (u : H) => regularizedKernel T n u) 1
    (fun n => (regularizedKernel T n).lipschitzWith.weaken (norm_regularizedKernel_le_one T n))
  have hclosed : IsClosed {z : H | Tendsto (fun n => regularizedKernel T n z) atTop (𝓝 0)} :=
    hequi.equicontinuous.isClosed_setOfPred_tendsto (f := fun _ => (0:H)) continuous_const
  have hsub : (T.adjoint.range : Set H) ⊆ {z : H | Tendsto (fun n => regularizedKernel T n z) atTop (𝓝 0)} := by
    rintro _ ⟨v,rfl⟩
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => regularizedKernel_adjoint_bound T n v)
    apply Filter.Tendsto.const_div_atTop
    exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hzero := closure_minimal hsub hclosed hy
  have hsum : ∀ n, regularizedKernel T n x = regularizedKernel T n y + kernelProjection T x := by
    intro n
    rw [← regularizedKernel_of_mem_ker T n (kernelProjection_mem T x),← map_add]
    congr 1
    exact (sub_add_cancel x _).symm
  simpa only [hsum,zero_add] using (show Tendsto (fun n => regularizedKernel T n y + kernelProjection T x)
    atTop (𝓝 (0 + kernelProjection T x)) from hzero.add_const _)

end PeriodicAcoustic
