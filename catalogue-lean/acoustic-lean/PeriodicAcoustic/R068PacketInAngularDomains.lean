import PeriodicAcoustic.R068PacketOperatorDomain
import PeriodicAcoustic.R068PacketSmoothBump

/-! The same normalized test packet at scale `N` lies in all the
physical angular operator domains, through the smooth differential core. -/

noncomputable section

open MeasureTheory Set
open scoped Topology NNReal ENNReal Manifold ContDiff

namespace PeriodicAcoustic.Remark068

def angularPacketLength (N : ℕ) : ℝ := (Real.sqrt (N : ℝ))⁻¹

theorem angularPacketLength_sq (N : ℕ) :
    angularPacketLength N ^ 2 = (N : ℝ)⁻¹ := by
  rw [angularPacketLength,inv_pow,Real.sq_sqrt (by positivity)]

/-- A single smooth unit seed produces the common physical packets for
all positive integer heights. The coordinate density and smooth differential
core are supplied by the chosen angular chart and closed extensions. -/
theorem exists_common_unit_packets_in_angular_domains
    {M J : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace LocalPlane M] (e : OpenPartialHomeomorph M LocalPlane)
    (he : ContMDiffOn 𝓘(ℝ, LocalPlane) 𝓘(ℝ, LocalPlane) ∞ e e.source)
    (μ : Measure M) (ν : Measure LocalPlane) [ν.IsAddHaarMeasure]
    (ρ : LocalPlane → ℝ≥0)
    (hρ : ContDiff ℝ ∞ (fun x => (ρ x : ℝ))) (hρMeas : Measurable ρ)
    (hρPos : ∀ x, 0 < (ρ x : ℝ))
    (hDensity :
      Measure.map e.toHomeomorphSourceTarget.toMeasurableEquiv (Measure.comap Subtype.val μ) =
        (Measure.comap Subtype.val ν : Measure e.target).withDensity
          (fun x : e.target => (ρ x : ℝ≥0∞)))
    (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) {R : ℝ}
    (hR : 0 < R) (hTarget : Metric.closedBall a R ⊆ e.target)
    (P : J → (Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)) (Q : J → SmoothChartL2Test M μ → Lp ℂ 2 μ)
    (hExtension : ∀ j, closure (range fun v : SmoothChartL2Test M μ => (v.toLp,Q j v)) ⊆ (P j).graph) :
    ∃ χ : LocalPlane → ℂ, ContDiff ℝ ∞ χ ∧ Function.support χ ⊆ Metric.ball 0 R ∧
      (∫ x, ‖χ x‖^2 ∂ν) = 1 ∧
      ∀ N : ℕ, 0 < N →
        let U (x : LocalPlane) := packetPlaneWave ((N : ℝ)⁻¹) a ξ x *
          scaledPacketEnvelope χ (angularPacketLength N) a x
        ∃ v : SmoothChartL2Test M μ,
          v.value = extendChartPacket e (inverseHalfDensity ρ U) ∧ ‖v.toLp‖ = 1 ∧
            ∀ j, (v.toLp,Q j v) ∈ (P j).graph := by
  obtain ⟨χ,hχ,hχSupport,hUnit⟩ := exists_smooth_unit_planar_bump ν hR
  refine ⟨χ,hχ,hχSupport,hUnit,?_⟩
  intro N hN U
  let r := angularPacketLength N
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hOne : r ≤ 1 := by
    have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
    have hS : 1 ≤ Real.sqrt (N : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
    exact inv_le_one_of_one_le₀ hS
  have hUEq : U = fun x => packetPlaneWave (r^2) a ξ x * scaledPacketEnvelope χ r a x := by
    funext x
    dsimp only [U,r]
    rw [angularPacketLength_sq]
  obtain ⟨hSmooth,hSupported,hNormalized⟩ := smooth_unit_planar_packet ν χ hχ hR.le hχSupport hUnit
    a ξ hr hOne
  rw [← hUEq] at hSmooth hSupported hNormalized
  exact chart_halfDensity_unit_test_in_closed_domains e he μ ν ρ hρ hρMeas hρPos
    hDensity U hSmooth (isCompact_closedBall _ _) hTarget hSupported hNormalized P Q hExtension

end PeriodicAcoustic.Remark068
