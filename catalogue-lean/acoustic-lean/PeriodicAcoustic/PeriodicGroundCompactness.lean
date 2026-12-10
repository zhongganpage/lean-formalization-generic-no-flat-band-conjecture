import PeriodicAcoustic.PeriodicGround
import PeriodicAcoustic.GroundStateCompactness

/-! Compactness of normalized minimizing sequences for the scalar periodic ground energy. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped InnerProductSpace Topology

namespace PeriodicAcoustic.Remark066

open Class18 Class69
open private complex_re_inner_self_eq_sq frozenCircle_norm_sq from PeriodicAcoustic.PeriodicGround

attribute [local instance] circleHaarMeasureSpace

theorem normalizedCircleGroundEnergy_minimizing_subsequence
    {a : ℝ} (ha : 0 < a) (V : C(UnitAddCircle, ℝ)) (u : ℕ → frozenCircleGraph)
    (hn : ∀ n, ‖frozenCircleValue (u n)‖ = 1)
    (hE : Tendsto (fun n => (inner ℂ (u n) (circleGroundPencil a V (u n))).re) atTop
      (𝓝 (normalizedCircleGroundEnergy a V))) :
    ∃ (σ : ℕ → ℕ) (v : frozenCircleGraph), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v) ∧
      ‖frozenCircleValue v‖ = 1 ∧
      (inner ℂ v (circleGroundPencil a V v)).re = normalizedCircleGroundEnergy a V := by
  let e := normalizedCircleGroundEnergy a V
  let c := ‖axialCircleProfileMultiplier V‖ + 1
  let M := frozenCircleValue.adjoint.comp frozenCircleValue
  let P := circleGroundPencil a V + (c : ℂ) • M
  have hP (v : frozenCircleGraph) : (inner ℂ v (P v)).re =
      (inner ℂ v (circleGroundPencil a V v)).re + c * ‖frozenCircleValue v‖^2 := by
    have hM : inner ℂ v (M v) = inner ℂ (frozenCircleValue v) (frozenCircleValue v) :=
      frozenCircleValue.adjoint_inner_right v (frozenCircleValue v)
    have hsm : inner ℂ v ((c : ℂ) • M v) = (c : ℂ) * inner ℂ v (M v) :=
      inner_smul_right v _ (c : ℂ)
    change (inner ℂ v (circleGroundPencil a V v + (c : ℂ) • M v)).re = _
    rw [inner_add_right, hsm, hM, Complex.add_re, Complex.re_ofReal_mul,
      complex_re_inner_self_eq_sq]
  have hd : 0 < min a 1 := lt_min ha zero_lt_one
  have hPc : ComplexCoercive P (min a 1) := by
    intro v
    let f := frozenCircleValue v
    let g := frozenCircleMomentum v
    have hq : -(‖axialCircleProfileMultiplier V‖ * ‖f‖^2) ≤
        (inner ℂ f (axialCircleProfileMultiplier V f)).re := by
      have h₀ := neg_le_abs (inner ℂ f (axialCircleProfileMultiplier V f)).re
      have h₁ := Complex.abs_re_le_norm (inner ℂ f (axialCircleProfileMultiplier V f))
      have h₂ := norm_inner_le_norm (𝕜 := ℂ) f (axialCircleProfileMultiplier V f)
      have h₃ := mul_le_mul_of_nonneg_left ((axialCircleProfileMultiplier V).le_opNorm f) (norm_nonneg f)
      nlinarith only [h₀, h₁, h₂, h₃]
    rw [hP, circleGroundPencil_pairing, Complex.add_re, Complex.re_ofReal_mul,
      complex_re_inner_self_eq_sq, frozenCircle_norm_sq]
    have hf := mul_le_mul_of_nonneg_right (min_le_right a 1) (sq_nonneg ‖f‖)
    have hg := mul_le_mul_of_nonneg_right (min_le_left a 1) (sq_nonneg ‖g‖)
    dsimp [c]
    dsimp [f, g] at hf hg hq
    nlinarith only [hf, hg, hq]
  obtain ⟨_, _, he, _⟩ := normalizedCircleGroundEnergy_attained ha V
  have hlow (v : frozenCircleGraph) :
      (e + c) * ‖frozenCircleValue v‖^2 ≤ (inner ℂ v (P v)).re := by
    rw [hP, add_mul]
    exact add_le_add (he v) le_rfl
  have he' : Tendsto (fun n => (inner ℂ (u n) (P (u n))).re) atTop (𝓝 (e + c)) := by
    simpa only [hP, hn, one_pow, mul_one] using hE.add_const c
  obtain ⟨σ, v, hσ, hv, hvn, hvE⟩ := compact_ground_state_subsequence P frozenCircleValue
    isCompactOperator_frozenCircleValue hd hPc hlow u hn he'
  refine ⟨σ, v, hσ, hv, hvn, ?_⟩
  rw [hP, hvn, one_pow, mul_one] at hvE
  exact add_right_cancel hvE


end PeriodicAcoustic.Remark066
