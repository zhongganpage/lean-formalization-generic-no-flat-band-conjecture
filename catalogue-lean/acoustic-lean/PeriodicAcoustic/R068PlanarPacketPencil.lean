import PeriodicAcoustic.R068PacketProfileRegularity
import PeriodicAcoustic.R068PacketSmoothBump

/-! Assemble the verified physical principal and lower rows of a finite
coordinate differential pencil into a single packet residual estimate. -/

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal ContDiff

namespace PeriodicAcoustic.Remark068

structure PlanarPacketPencil (I K : Type*) where
  principal : I → LocalPlane → ℂ
  left : I → LocalPlane
  right : I → LocalPlane
  principalLipschitz : I → ℝ≥0
  lipschitz_principal : ∀ i, LipschitzWith (principalLipschitz i) (principal i)
  principalBound : I → ℝ
  norm_principal_le : ∀ i x, ‖principal i x‖ ≤ principalBound i
  first : K → LocalPlane → ℂ
  zero : K → LocalPlane → ℂ
  continuous_first : ∀ k, Continuous (first k)
  continuous_zero : ∀ k, Continuous (zero k)
  firstDirection : K → LocalPlane
  firstBound : K → ℝ
  zeroBound : K → ℝ
  norm_first_le : ∀ k x, ‖first k x‖ ≤ firstBound k
  norm_zero_le : ∀ k x, ‖zero k x‖ ≤ zeroBound k

namespace PlanarPacketPencil

variable {I K : Type*} (P : PlanarPacketPencil I K)

def principalRow (h : ℝ) (u : LocalPlane → ℂ) (i : I) (x : LocalPlane) : ℂ :=
  P.principal i x * semiclassicalMomentum h (P.left i)
    (semiclassicalMomentum h (P.right i) u) x

def lowerRow (h : ℝ) (u : LocalPlane → ℂ) (k : K) (x : LocalPlane) : ℂ :=
  h * P.first k x * semiclassicalMomentum h (P.firstDirection k) u x +
    (h^2 : ℝ) * P.zero k x * u x

def symbolRow (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) (i : I) : ℂ :=
  P.principal i a * (ξ (P.left i) : ℂ) * (ξ (P.right i) : ℂ)

def residualRow (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (h : ℝ) (u : LocalPlane → ℂ) : I ⊕ K → LocalPlane → ℂ
  | Sum.inl i => fun x => P.principalRow h u i x - P.symbolRow a ξ i * u x
  | Sum.inr k => P.lowerRow h u k

variable [Fintype I] [Fintype K]

def eval (h : ℝ) (u : LocalPlane → ℂ) (x : LocalPlane) : ℂ :=
  (∑ i, P.principalRow h u i x) + ∑ k, P.lowerRow h u k x

def frozenSymbol (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) : ℂ :=
  ∑ i, P.symbolRow a ξ i

theorem residual_eq_sum (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    (h : ℝ) (u : LocalPlane → ℂ) (x : LocalPlane) :
    P.eval h u x - P.frozenSymbol a ξ * u x = ∑ l, P.residualRow a ξ h u l x := by
  rw [Fintype.sum_sum_type]
  simp only [residualRow,eval,frozenSymbol,Finset.sum_sub_distrib,Finset.sum_mul]
  ring

private def principalCost (ν : Measure LocalPlane) (χ : LocalPlane → ℂ) (R : ℝ)
    (ξ : LocalPlane →L[ℝ] ℝ) (i : I) : ℝ :=
  4 * ∑ j, (principalPacketWeights (P.principalLipschitz i) R (P.principalBound i)
    (ξ (P.left i)) (ξ (P.right i)) j)^2 *
      (∫ x, ‖principalPacketProfiles χ (P.left i) (P.right i) j x‖^2 ∂ν)

private def lowerCost (ν : Measure LocalPlane) (χ : LocalPlane → ℂ)
    (ξ : LocalPlane →L[ℝ] ℝ) (k : K) : ℝ :=
  2 * ∑ j, (lowerPacketWeights (P.firstBound k) (P.zeroBound k)
    (ξ (P.firstDirection k)) j)^2 *
      (∫ x, ‖lowerPacketProfiles χ (P.firstDirection k) j x‖^2 ∂ν)

/-- The frozen symbol residual of the full planar coordinate differential
pencil is bounded by an explicit fixed constant times the semiclassical
parameter in squared (L^2). The hypotheses beyond coefficient bounds are
integrability of the smooth local profiles and rows. -/
theorem packet_eval_residual_integral_bound
    (ν : Measure LocalPlane) [ν.IsAddHaarMeasure] (χ : LocalPlane → ℂ)
    (hχ : Differentiable ℝ χ) (hχ' : ∀ w : LocalPlane,
      Differentiable ℝ (fun x => fderiv ℝ χ x w))
    (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hSupp : ∀ x, χ x ≠ 0 → ‖x‖ ≤ R)
    (hPrincipal : ∀ i j, Integrable (fun x =>
      ‖principalPacketProfiles χ (P.left i) (P.right i) j x‖^2) ν)
    (hLower : ∀ k j, Integrable (fun x =>
      ‖lowerPacketProfiles χ (P.firstDirection k) j x‖^2) ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      let u (x : LocalPlane) := packetPlaneWave (r^2) a ξ x * scaledPacketEnvelope χ r a x
      (∀ l, AEStronglyMeasurable (P.residualRow a ξ (r^2) u l) ν) →
      (∀ l, Integrable (fun x => ‖P.residualRow a ξ (r^2) u l x‖^2) ν) →
        (∫ x, ‖P.eval (r^2) u x - P.frozenSymbol a ξ * u x‖^2 ∂ν) ≤ r^2*C := by
  let Cost : I ⊕ K → ℝ := Sum.elim (P.principalCost ν χ R ξ) (P.lowerCost ν χ ξ)
  let A := (Fintype.card (I ⊕ K) : ℝ) * ∑ l, Cost l
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro r hr hOne u hMeas hInt
  have hRows (l : I ⊕ K) :
      (∫ x, ‖P.residualRow a ξ (r^2) u l x‖^2 ∂ν) ≤ r^2*Cost l := by
    cases l with
    | inl i =>
      have h := packet_principal_row_integral_bound ν (P.principal i) (P.lipschitz_principal i)
        (P.norm_principal_le i) χ hχ a (P.left i) (P.right i) ξ (hχ' (P.right i))
        hr hOne hR hSupp (hPrincipal i) (hMeas (Sum.inl i))
      change _ ≤ r^2 * P.principalCost ν χ R ξ i
      simpa only [principalCost,residualRow,principalRow,symbolRow,u,← mul_assoc] using h
    | inr k =>
      have hr4 : (r^2)^2 = r^4 := by ring
      have hMk : AEStronglyMeasurable (fun x =>
          (r^2 : ℝ) * P.first k x * semiclassicalMomentum (r^2) (P.firstDirection k) u x +
          (r^4 : ℝ) * P.zero k x * u x) ν := by
        have heq : P.residualRow a ξ (r^2) u (Sum.inr k) = (fun x =>
            (r^2 : ℝ) * P.first k x * semiclassicalMomentum (r^2) (P.firstDirection k) u x +
            (r^4 : ℝ) * P.zero k x * u x) := by
          funext x
          simp only [residualRow,lowerRow,hr4]
        rw [← heq]
        exact hMeas (Sum.inr k)
      have h := packet_lower_rows_integral_bound ν (P.first k) (P.zero k)
        (P.norm_first_le k) (P.norm_zero_le k) χ hχ a (P.firstDirection k) ξ hr hOne
        (hLower k) hMk
      change _ ≤ r^2 * P.lowerCost ν χ ξ k
      simpa only [lowerCost,residualRow,lowerRow,hr4,u,← mul_assoc] using h
  simp_rw [P.residual_eq_sum a ξ (r^2) u]
  have h := finite_packet_rows_integral_bound ν (P.residualRow a ξ (r^2) u) Cost hMeas hInt hRows
  have hA : (∫ x, ‖∑ l, P.residualRow a ξ (r^2) u l x‖^2 ∂ν) ≤ r^2*A := by
    simpa only [A,mul_assoc] using h
  exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))

/-- Smooth bounded coordinate coefficients and a compactly supported
smooth packet seed supply all required row integrability. -/
theorem smooth_packet_eval_residual_integral_bound
    (ν : Measure LocalPlane) [ν.IsAddHaarMeasure] (χ : LocalPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (a : LocalPlane) (ξ : LocalPlane →L[ℝ] ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hSupp : Function.support χ ⊆ Metric.ball 0 R)
    (hUnit : (∫ x, ‖χ x‖^2 ∂ν) = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      let u (x : LocalPlane) := packetPlaneWave (r^2) a ξ x * scaledPacketEnvelope χ r a x
      (∫ x, ‖P.eval (r^2) u x - P.frozenSymbol a ξ * u x‖^2 ∂ν) ≤ r^2*C := by
  have hClosed : Function.support χ ⊆ Metric.closedBall 0 R :=
    hSupp.trans Metric.ball_subset_closedBall
  have hCompact : HasCompactSupport χ := (isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_tsupport χ) (closure_minimal hClosed Metric.isClosed_closedBall)
  obtain ⟨C,hC,hBound⟩ := P.packet_eval_residual_integral_bound ν χ
    (hχ.differentiable (by simp)) (fun w =>
      (smooth_planar_directional_derivative hχ w).differentiable (by simp))
    a ξ hR (fun z hz => by simpa using hClosed hz)
    (fun i => integrable_sq_norm_principalPacketProfiles ν hχ hCompact (P.left i) (P.right i))
    (fun k => integrable_sq_norm_lowerPacketProfiles ν hχ hCompact (P.firstDirection k))
  refine ⟨C,hC,?_⟩
  intro r hr hOne u
  obtain ⟨hU,hUSupp,_⟩ := smooth_unit_planar_packet ν χ hχ hR hSupp hUnit a ξ hr hOne
  have hUCompact : HasCompactSupport u := (isCompact_closedBall a R).of_isClosed_subset
    (isClosed_tsupport u) (closure_minimal hUSupp Metric.isClosed_closedBall)
  have hc (l : I ⊕ K) : Continuous (P.residualRow a ξ (r^2) u l) := by
    cases l with
    | inl i =>
      exact ((P.lipschitz_principal i).continuous.mul
        (smooth_semiclassicalMomentum (smooth_semiclassicalMomentum hU (r^2) (P.right i))
          (r^2) (P.left i)).continuous).sub (continuous_const.mul hU.continuous)
    | inr k =>
      exact ((continuous_const.mul (P.continuous_first k)).mul
        (smooth_semiclassicalMomentum hU (r^2) (P.firstDirection k)).continuous).add
        ((continuous_const.mul (P.continuous_zero k)).mul hU.continuous)
  have hp (l : I ⊕ K) : HasCompactSupport (P.residualRow a ξ (r^2) u l) := by
    cases l with
    | inl i =>
      exact ((hasCompactSupport_semiclassicalMomentum
        (hasCompactSupport_semiclassicalMomentum hUCompact (r^2) (P.right i)) (r^2)
          (P.left i)).mul_left (f := P.principal i)).sub (hUCompact.mul_left)
    | inr k =>
      exact ((hasCompactSupport_semiclassicalMomentum hUCompact (r^2)
        (P.firstDirection k)).mul_left).add (hUCompact.mul_left)
  exact hBound r hr hOne (fun l => (hc l).aestronglyMeasurable)
    (fun l => integrable_sq_norm_of_compact_planar_profile ν (hc l) (hp l))

end PlanarPacketPencil

end PeriodicAcoustic.Remark068
