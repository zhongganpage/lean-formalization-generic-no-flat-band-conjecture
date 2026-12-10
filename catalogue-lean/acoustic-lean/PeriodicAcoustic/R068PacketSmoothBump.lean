import PeriodicAcoustic.R068PacketDilation
import PeriodicAcoustic.R068PacketModulation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A normalized compact smooth seed and the corresponding actual packet
on a fixed coordinate ball. -/

noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff

namespace PeriodicAcoustic.Remark068

theorem exists_smooth_unit_planar_bump (ν : Measure LocalPlane) [ν.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 < R) :
    ∃ χ : LocalPlane → ℂ, ContDiff ℝ ∞ χ ∧ Function.support χ ⊆ Metric.ball 0 R ∧
      (∫ x, ‖χ x‖^2 ∂ν) = 1 := by
  let b : ContDiffBump (0 : LocalPlane) :=
    ⟨R/2,R,by positivity,by linarith⟩
  have hSuppSq : Function.support (fun x : LocalPlane => (b x)^2) = Function.support b := by
    ext x
    simp [Function.mem_support]
  have hCompact : HasCompactSupport (fun x : LocalPlane => (b x)^2) := by
    change IsCompact (closure (Function.support (fun x : LocalPlane => (b x)^2)))
    rw [hSuppSq]
    exact b.hasCompactSupport
  have hIntegrable : Integrable (fun x : LocalPlane => (b x)^2) ν :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport hCompact
  let D : ℝ := ∫ x, (b x)^2 ∂ν
  have hD : 0 < D := by
    apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (b x)) hIntegrable).mpr
    rw [hSuppSq,b.support_eq]
    exact Metric.measure_ball_pos ν _ hR
  let χ (x : LocalPlane) : ℂ := ((Real.sqrt D)⁻¹*b x : ℝ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp
    ((contDiff_const : ContDiff ℝ ∞ (fun _ : LocalPlane => (Real.sqrt D)⁻¹)).mul b.contDiff)
  refine ⟨χ,hχ,?_,?_⟩
  · intro x hx
    have h : x ∈ Function.support b := by
      by_contra he
      exact hx (by simp [χ,Function.notMem_support.mp he])
    rwa [b.support_eq] at h
  · change (∫ x, ‖(((Real.sqrt D)⁻¹*b x : ℝ) : ℂ)‖^2 ∂ν) = 1
    simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
    rw [integral_const_mul,inv_pow,Real.sq_sqrt hD.le]
    exact inv_mul_cancel₀ hD.ne'

/-- The modulated coordinate packet has norm one, is smooth, and has
support within the closed ball prescribed by the seed. -/
theorem smooth_unit_planar_packet (ν : Measure LocalPlane) [ν.IsAddHaarMeasure]
    (χ : LocalPlane → ℂ) (hχ : ContDiff ℝ ∞ χ) {R r : ℝ} (hR : 0 ≤ R)
    (hSupp : Function.support χ ⊆ Metric.ball 0 R)
    (hUnit : (∫ x, ‖χ x‖^2 ∂ν) = 1)
    (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) (hr : 0 < r) (hOne : r ≤ 1) :
    let U (x : LocalPlane) := packetPlaneWave (r^2) a ξ x * scaledPacketEnvelope χ r a x
    ContDiff ℝ ∞ U ∧ Function.support U ⊆ Metric.closedBall a R ∧
      (∫ x, ‖U x‖^2 ∂ν) = 1 := by
  intro U
  have hMap : ContDiff ℝ ∞ (fun x : LocalPlane => x-a) := contDiff_id.sub contDiff_const
  have hSeed : ContDiff ℝ ∞ (scaledPacketEnvelope χ r a) :=
    (hχ.comp ((contDiff_const : ContDiff ℝ ∞ (fun _ : LocalPlane => r⁻¹)).smul hMap)).const_smul r⁻¹
  have hPhaseArg : ContDiff ℝ ∞ (fun x : LocalPlane => ξ (x-a)/r^2) :=
    (ξ.contDiff.comp hMap).div_const _
  have hPhase : ContDiff ℝ ∞ (packetPlaneWave (r^2) a ξ) :=
    ((Complex.ofRealCLM.contDiff.comp hPhaseArg).mul contDiff_const).cexp
  refine ⟨hPhase.mul hSeed,?_,?_⟩
  · intro x hx
    have h : χ (r⁻¹ • (x-a)) ≠ 0 := by
      intro he
      exact hx (by simp [U,scaledPacketEnvelope,he])
    have h₀ := Metric.mem_ball.mp (hSupp h)
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_lt_iff₀ hr] at h₀
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact h₀.le.trans (by simpa using mul_le_mul_of_nonneg_right hOne hR)
  · simpa only [U,norm_mul,packetPlaneWave_norm,one_mul,scaledPacketEnvelope_l2_sq ν χ hr a] using hUnit

end PeriodicAcoustic.Remark068
