import PeriodicAcoustic.R068PacketInAngularDomains
import PeriodicAcoustic.R068PacketResidualTransport
import PeriodicAcoustic.R068PlanarPacketPencil

/-! A common normalized chart packet has the required residual bound for
the actual physical closed operators on their common domain. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal Manifold ContDiff BigOperators

namespace PeriodicAcoustic.Remark068

/-- Produce actual smooth global graph vectors whose summed squared
semiclassical residuals are (O(N^{-1})) at every integer height.
The model describes the local differential expression on smooth inputs. -/
theorem exists_angular_packets_with_physical_residual_bound
    {M J I K : Type*} [Fintype J] [Fintype I] [Fintype K]
    [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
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
    (hExtension : ∀ j, closure (range fun v : SmoothChartL2Test M μ => (v.toLp,Q j v)) ⊆ (P j).graph)
    (D : J → (M → ℂ) → M → ℂ) (L : J → (LocalPlane → ℂ) → LocalPlane → ℂ)
    (hAction : ∀ j (v : SmoothChartL2Test M μ), (Q j v : M → ℂ) =ᵐ[μ] D j v.value)
    (hCoordinate : ∀ j (f : M → ℂ) (g : LocalPlane → ℂ),
      EqOn f (fun x => g (e x)) e.source → ∀ x ∈ e.source, D j f x = L j g (e x))
    (hGlobal : ∀ j (f : M → ℂ) (x : M), (f =ᶠ[𝓝 x] fun _ => 0) → D j f x = 0)
    (hLocal : ∀ j (g : LocalPlane → ℂ) (x : LocalPlane),
      (g =ᶠ[𝓝 x] fun _ => 0) → L j g x = 0)
    (model : J → PlanarPacketPencil I K) (target : J → ℝ)
    (hModel : ∀ j (h : ℝ) (f : LocalPlane → ℂ), ContDiff ℝ ∞ f →
      (fun y => halfDensityCoordinateOperator ρ
        (fun g z => ((h^2 : ℝ) : ℂ) * L j g z) f y) = (model j).eval h f)
    (hSymbol : ∀ j, (model j).frozenSymbol a ξ = (target j : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∃ (u : Lp ℂ 2 μ) (Pu : J → Lp ℂ 2 μ),
      ‖u‖ = 1 ∧ (∀ j, (u,Pu j) ∈ (P j).graph) ∧
      (∑ j, ‖((((N : ℝ)^2)⁻¹ : ℝ) : ℂ) • Pu j - (target j : ℂ) • u‖^2) ≤ C / (N : ℝ) := by
  obtain ⟨χ,hχ,hSupp,hUnit,hV⟩ := exists_common_unit_packets_in_angular_domains
    e he μ ν ρ hρ hρMeas hρPos hDensity a ξ hR hTarget P Q hExtension
  choose C hC hBound using fun j =>
    (model j).smooth_packet_eval_residual_integral_bound ν χ hχ a ξ hR.le hSupp hUnit
  refine ⟨∑ j, C j,Finset.sum_nonneg (fun j _ => hC j),?_⟩
  intro N hN
  let r := angularPacketLength N
  let h : ℝ := (N : ℝ)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hOne : r ≤ 1 := by
    have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
    have hS : 1 ≤ Real.sqrt (N : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN₁
    exact inv_le_one_of_one_le₀ hS
  have hrh : r^2 = h := angularPacketLength_sq N
  have hScale : h^2 = ((N : ℝ)^2)⁻¹ := inv_pow _ _
  let U (x : LocalPlane) := packetPlaneWave h a ξ x * scaledPacketEnvelope χ r a x
  obtain ⟨hU,hUSupp,_⟩ :
      ContDiff ℝ ∞ U ∧ Function.support U ⊆ Metric.closedBall a R ∧
        (∫ x, ‖U x‖^2 ∂ν) = 1 := by
    simpa only [hrh,U] using smooth_unit_planar_packet ν χ hχ hR.le hSupp hUnit a ξ hr hOne
  obtain ⟨v,hv,hvUnit,hGraph⟩ := hV N hN
  refine ⟨v.toLp,fun j => Q j v,hvUnit,hGraph,?_⟩
  rw [← hScale,div_eq_mul_inv,mul_comm,Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  let c : ℂ := (h^2 : ℝ)
  let lam : ℂ := (target j : ℂ)
  let D' (f : M → ℂ) (x : M) : ℂ := c * D j f x
  let L' (g : LocalPlane → ℂ) (y : LocalPlane) : ℂ := c * L j g y
  let w : Lp ℂ 2 μ := c • Q j v - lam • v.toLp
  have hW : (w : M → ℂ) =ᵐ[μ] fun x => D' v.value x - lam * v.value x := by
    have hSub := Lp.coeFn_sub (c • Q j v) (lam • v.toLp)
    have hQ := Lp.coeFn_smul c (Q j v)
    have hV := Lp.coeFn_smul lam v.toLp
    filter_upwards [hSub,hQ,hV,hAction j v,v.memLp.coeFn_toLp] with x hs hq hv' ha hb
    change w x = (c • Q j v) x - (lam • v.toLp) x at hs
    rw [hs,hq,hv']
    change c * Q j v x - lam * v.toLp x = _
    change v.toLp x = v.value x at hb
    rw [ha,hb]
  have hNorm : ‖w‖^2 = ∫ x, ‖w x‖^2 ∂μ := by
    have hEq := norm_sq_toLp_of_integral_sq μ (w : M → ℂ) (Lp.memLp w)
    rwa [Lp.toLp_coeFn] at hEq
  change ‖w‖^2 ≤ h * C j
  rw [hNorm,integral_congr_ae (hW.mono fun x hx => by rw [hx]),hv]
  have hTransport := chart_halfDensity_differential_residual_norm_sq e μ ν ρ hρMeas
    (fun x _ => hρPos x) hDensity D' L'
    (fun f g hEq x hx => by simp only [D',L',hCoordinate j f g hEq x hx])
    (fun f x hx => by simp [D',hGlobal j f x hx])
    (fun g y hy => by simp [L',hLocal j g y hy])
    U (isCompact_closedBall a R) hTarget hUSupp lam
  change _ = _ at hTransport
  rw [hTransport]
  simp only [L',c,hModel j h U hU,lam,← hSymbol j]
  simpa only [hrh,U] using hBound j r hr hOne

end PeriodicAcoustic.Remark068
