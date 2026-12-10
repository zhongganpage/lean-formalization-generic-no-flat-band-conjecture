import PeriodicAcoustic.AnalyticInvariantGraph
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Quantitative alignment of a nearby eigenspace with the eigenspace at a
reducing centre. Only the lower block equation is needed for this estimate. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace PeriodicAcoustic

theorem eventually_norm_exterior_le_multiple {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (C : ℂ → X →L[ℂ] Y) (D : ℂ → Y →L[ℂ] Y) (s μ : ℂ)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s) (hc : C s = 0)
    (hu : IsUnit (D s - μ • ContinuousLinearMap.id ℂ Y)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), ∀ x y, C p.1 x + D p.1 y = p.2 • y → ‖y‖ ≤ δ*‖x‖ := by
  let J (p : ℂ × ℂ) := D p.1 - p.2 • ContinuousLinearMap.id ℂ Y
  have hj : ContinuousAt J (s,μ) := (hD.continuousAt.comp continuousAt_fst).sub
    (continuousAt_snd.smul continuousAt_const)
  have hut : IsUnit (J (s,μ)) := hu
  have hJ : ∀ᶠ p in 𝓝 (s,μ), IsUnit (J p) := hj.tendsto (Units.isOpen.mem_nhds hut)
  let S (p : ℂ × ℂ) := (Ring.inverse (J p)).comp (C p.1)
  have hinv : ContinuousAt (fun p => Ring.inverse (J p)) (s,μ) :=
    ((analyticOnNhd_inverse (𝕜 := ℂ) (A := Y →L[ℂ] Y)) _ hut).continuousAt.comp (f := J) hj
  have hS : ContinuousAt S (s,μ) := hinv.clm_comp (hC.continuousAt.comp continuousAt_fst)
  have h0 : S (s,μ) = 0 := by simp [S, hc]
  have hn : ∀ᶠ p in 𝓝 (s,μ), ‖S p‖ < δ := hS.norm.tendsto
    (gt_mem_nhds (show ‖S (s,μ)‖ < δ by simpa only [h0, norm_zero] using hδ))
  filter_upwards [hJ, hn] with p hp hnorm
  intro x y hy
  have hJy : J p y = -(C p.1 x) := by
    change D p.1 y - p.2 • y = -(C p.1 x)
    rw [← hy]
    abel
  have hLEFT : Ring.inverse (J p) * J p = 1 := by rw [← hp.unit_spec, Ring.inverse_unit]; exact hp.unit.inv_val
  have hRy : Ring.inverse (J p) (J p y) = y := congrArg (fun L : Y →L[ℂ] Y => L y) hLEFT
  rw [hJy, map_neg] at hRy
  calc ‖y‖ = ‖S p x‖ := by rw [← hRy, norm_neg]; rfl
    _ ≤ ‖S p‖ * ‖x‖ := (S p).le_opNorm x
    _ ≤ δ*‖x‖ := mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg x)

theorem eventually_norm_exterior_le_interior {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (C : ℂ → X →L[ℂ] Y) (D : ℂ → Y →L[ℂ] Y) (s μ : ℂ)
    (hC : AnalyticAt ℂ C s) (hD : AnalyticAt ℂ D s) (hc : C s = 0)
    (hu : IsUnit (D s - μ • ContinuousLinearMap.id ℂ Y)) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (s,μ), ∀ x y, C p.1 x + D p.1 y = p.2 • y → ‖y‖ ≤ ‖x‖ := by
  simpa only [one_mul] using eventually_norm_exterior_le_multiple C D s μ hC hD hc hu 1 zero_lt_one

/-- In an orthogonal decomposition u=x+y with ‖y‖≤‖x‖, a unit u has overlap
at least 1/2 with the normalized x. -/
theorem exists_normalized_overlap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (x : V) (y : Vᗮ) (h₁ : ‖x.1 + y.1‖ = 1) (hsmall : ‖y‖ ≤ ‖x‖) :
    ∃ v : V, ‖v.1‖ = 1 ∧ 1/2 ≤ ‖inner ℂ v.1 (x.1 + y.1)‖ := by
  have htri := norm_add_le x.1 y.1
  have hh : 1/2 ≤ ‖x.1‖ := by change ‖y.1‖ ≤ ‖x.1‖ at hsmall; linarith only [htri,h₁,hsmall]
  have hpos : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) hh
  let c : ℂ := (‖x.1‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖x.1‖⁻¹ := by simp [c]
  refine ⟨c • x, ?_, ?_⟩
  · change ‖c • x.1‖ = 1
    rw [norm_smul, hc, inv_mul_cancel₀ hpos.ne']
  · change 1/2 ≤ ‖inner ℂ (c • x.1) (x.1 + y.1)‖
    rw [inner_smul_left, inner_add_right, y.property _ x.property, add_zero, norm_mul, Complex.norm_conj, hc,
      inner_self_eq_norm_sq_to_K]
    simpa [sq, ← mul_assoc, hpos.ne'] using hh

/-- A unit vector is within twice its exterior component of a unit vector in
the central subspace whenever its interior component is nonzero. -/
theorem exists_normalized_close {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : Submodule ℂ H) (x : V) (y : Vᗮ) (h₁ : ‖x.1 + y.1‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ‖y‖ ≤ δ * ‖x‖) :
    ∃ v : V, ‖v.1‖ = 1 ∧ ‖(x.1 + y.1)-v.1‖ ≤ 2*δ := by
  have htri := norm_add_le x.1 y.1
  rw [h₁] at htri
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x.1 y.1 (y.property _ x.property)
  rw [h₁] at hsq
  have hle : ‖x.1‖ ≤ 1 := by nlinarith [sq_nonneg ‖y.1‖, norm_nonneg x.1]
  change ‖y.1‖ ≤ δ * ‖x.1‖ at hsmall
  have hx : 0 < ‖x.1‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg x.1)
    rw [hz, mul_zero] at hsmall
    linarith only [hz, hsmall, htri]
  let c : ℂ := (‖x.1‖ : ℂ)⁻¹
  let v : V := c • x
  have hv : ‖v.1‖ = 1 := by change ‖c • x.1‖ = 1; simp [norm_smul,c,hx.ne']
  have hc : (‖x.1‖ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hscale : (‖x.1‖ : ℂ) • v.1 = x.1 := smul_inv_smul₀ hc _
  have hd : ‖x.1 - v.1‖ = 1-‖x.1‖ := calc
    _ = ‖((‖x.1‖ : ℂ) - 1) • v.1‖ := by rw [sub_smul, hscale, one_smul]
    _ = _ := by rw [norm_smul, hv, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  refine ⟨v,hv,?_⟩
  calc ‖(x.1+y.1)-v.1‖ = ‖(x.1-v.1)+y.1‖ := by congr 1; abel
    _ ≤ ‖x.1-v.1‖ + ‖y.1‖ := norm_add_le _ _
    _ ≤ 2*δ := by rw [hd]; nlinarith only [htri, hsmall, mul_le_mul_of_nonneg_left hle hδ.le]

end PeriodicAcoustic
