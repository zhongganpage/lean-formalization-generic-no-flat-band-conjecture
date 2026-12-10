import PeriodicAcoustic.R068RiccatiConcavity
import Mathlib.Analysis.Convex.Topology

/-! A direction-independent exponent for a connected quadratic shell forces
the additional affine waveform coefficient to vanish. -/

noncomputable section

namespace PeriodicAcoustic.Remark068

theorem affine_waveform_eq_scalar_of_common_shell_exponent
    {X : Type*} [TopologicalSpace X] {shell : Set X} (hShell : IsPreconnected shell)
    {ratio : X → ℝ} (hRatio : ContinuousOn ratio shell)
    {σ : ℝ} (hσ : 0 < σ) (V f : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (hr : ∀ z ∈ ratio '' shell, PositivePeriodicRiccati σ (fun t => V t + z*f t) (r z))
    (hIndependent : ∃ x ∈ shell, ∃ y ∈ shell, ratio x ≠ ratio y)
    (ν : ℝ) (hCalibrated : ∀ x ∈ shell, riccatiExponent (r (ratio x)) = ν) :
    f = 0 := by
  by_contra hNonzero
  let I := ratio '' shell
  have hI : Convex ℝ I := (hShell.image ratio hRatio).ordConnected.convex
  have hc := strictConcaveOn_riccatiExponent hσ hI V f hNonzero r hr
  obtain ⟨x,hx,y,hy,hxy⟩ := hIndependent
  have hx' : ratio x ∈ I := ⟨x,hx,rfl⟩
  have hy' : ratio y ∈ I := ⟨y,hy,rfl⟩
  have hz : (1/2 : ℝ)*ratio x + (1/2 : ℝ)*ratio y ∈ I :=
    hI hx' hy' (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w,hw,hz⟩ := hz
  have hHalf : 0 < (1/2 : ℝ) := by norm_num
  have hHalves : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hStrict := hc.2 hx' hy' hxy hHalf hHalf hHalves
  simp only [smul_eq_mul] at hStrict
  rw [← hz, hCalibrated x hx, hCalibrated y hy, hCalibrated w hw] at hStrict
  linarith

/-- A constant normalized value on the full unit cotangent shell is equivalent
to proportionality of the two degree-two homogeneous symbols. -/
theorem quadratic_eq_const_mul_of_unit_shell {X V : Type*} [Zero V] [SMul ℝ V]
    (q₀ q₁ : X → V → ℝ)
    (hPos : ∀ x v, v ≠ 0 → 0 < q₀ x v)
    (hZero₀ : ∀ x, q₀ x 0 = 0) (hZero₁ : ∀ x, q₁ x 0 = 0)
    (hHom₀ : ∀ x a v, q₀ x (a • v) = a^2 * q₀ x v)
    (hHom₁ : ∀ x a v, q₁ x (a • v) = a^2 * q₁ x v)
    (c : ℝ) (hc : ∀ x v, q₀ x v = 1 → q₁ x v = c) :
    ∀ x v, q₁ x v = c * q₀ x v := by
  intro x v
  by_cases h : v = 0
  · rw [h,hZero₁,hZero₀,mul_zero]
  have hp := hPos x v h
  let a : ℝ := (Real.sqrt (q₀ x v))⁻¹
  have ha : a^2 = (q₀ x v)⁻¹ := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hp.le]
  have hu : q₀ x (a • v) = 1 := by
    rw [hHom₀,ha,inv_mul_cancel₀ hp.ne']
  have he := hc x (a • v) hu
  rw [hHom₁,ha] at he
  calc
    q₁ x v = (q₀ x v) * ((q₀ x v)⁻¹ * q₁ x v) := by
      rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
    _ = c * q₀ x v := by rw [he,mul_comm]

/-- Apply the strict-concavity result on the geometric unit shell. The
parameter is the restriction of the second symbol to that shell. -/
theorem additional_quadratic_waveform_eq_zero_of_calibration
    {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] [Zero V] [SMul ℝ V]
    (q₀ q₁ : X → V → ℝ)
    (hShell : IsConnected {p : X × V | q₀ p.1 p.2 = 1})
    (hCont : ContinuousOn (fun p : X × V => q₁ p.1 p.2) {p | q₀ p.1 p.2 = 1})
    (hPos : ∀ x v, v ≠ 0 → 0 < q₀ x v)
    (hZero₀ : ∀ x, q₀ x 0 = 0) (hZero₁ : ∀ x, q₁ x 0 = 0)
    (hHom₀ : ∀ x a v, q₀ x (a • v) = a^2 * q₀ x v)
    (hHom₁ : ∀ x a v, q₁ x (a • v) = a^2 * q₁ x v)
    (hIndependent : ¬ ∃ c : ℝ, ∀ x v, q₁ x v = c * q₀ x v)
    {σ : ℝ} (hσ : 0 < σ) (V₀ f : ℝ → ℝ) (r : ℝ → ℝ → ℝ)
    (hr : ∀ x v, q₀ x v = 1 →
      PositivePeriodicRiccati σ (fun t => V₀ t + q₁ x v * f t) (r (q₁ x v)))
    (ν : ℝ) (hCalibrated : ∀ x v, q₀ x v = 1 → riccatiExponent (r (q₁ x v)) = ν) :
    f = 0 := by
  let S := {p : X × V | q₀ p.1 p.2 = 1}
  let ρ (p : X × V) := q₁ p.1 p.2
  refine affine_waveform_eq_scalar_of_common_shell_exponent
    (shell := S) (ratio := ρ) hShell.isPreconnected hCont hσ V₀ f r ?_ ?_ ν ?_
  · intro z hz
    obtain ⟨p,hp,hz⟩ := hz
    rw [← hz]
    exact hr p.1 p.2 hp
  · obtain ⟨x,hx⟩ := hShell.nonempty
    refine ⟨x,hx,?_⟩
    by_contra! hNo
    apply hIndependent
    refine ⟨ρ x, quadratic_eq_const_mul_of_unit_shell q₀ q₁ hPos hZero₀ hZero₁
      hHom₀ hHom₁ _ ?_⟩
    intro y v hy
    exact (hNo (y,v) hy).symm
  · rintro ⟨x,v⟩ hx
    exact hCalibrated x v hx

end PeriodicAcoustic.Remark068
