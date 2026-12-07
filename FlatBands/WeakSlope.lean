import FlatBands.AxialSlope
import FlatBands.Fibre
import FlatBands.FourierSign
import Mathlib.Analysis.Calculus.Deriv.Inv

open Filter Set
open scoped InnerProductSpace Topology

namespace FlatBands
open FourierTorus

variable {n : ℕ}

/-- Apply the Fourier sign test to a rescaled weak eigenpair. -/
theorem gap_derivative_of_weakEigenpair
    (h κ : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ)
    (ω : (Fin n → ℤ) → ℝ) (u : H1Torus n) {r μ μ' a B δ C : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hB : 0 < B)
    (hcoercive : ∀ w, a * ‖w‖ ^ 2 ≤ (h w w).re)
    (hbounded : ∀ v w, ‖h v w‖ ≤ B * ‖v‖ * ‖w‖)
    (hnorm : ‖h1TorusToL2 u‖ = 1)
    (hweak : ∀ v, κ v u + (r : ℂ) * h v u =
      (μ : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u))
    (hFH : μ' = (h u u).re)
    (hdiag : ∀ v, (κ v u).re - μ * (inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)).re =
      ∑' m, (ω m - μ) * (star (u.coeff m) * v.coeff m).re)
    (hgap : ∀ m, δ ≤ |ω m - μ|)
    (hweight : ∀ m, |ω m - μ| ≤ C * weight n m) :
    a * δ / B ≤ r * μ' := by
  let v := signFlip ω μ u
  have hv : ‖v‖ = ‖u‖ := norm_signFlip ω μ u
  have hterm := gap_le_tsum_signFlip_pairing ω μ u hgap hweight
  have hlow :
      δ ≤ (κ v u).re - μ * (inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)).re := by
    rw [hdiag v]
    simpa [v, hnorm] using hterm
  have heq := congrArg Complex.re (hweak v)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at heq
  have hpair : ‖h v u‖ ≤ B * ‖u‖ ^ 2 := by
    calc
      ‖h v u‖ ≤ B * ‖v‖ * ‖u‖ := hbounded v u
      _ = B * ‖u‖ ^ 2 := by rw [hv]; ring
  have hco : a * ‖u‖ ^ 2 ≤ μ' := by rw [hFH]; exact hcoercive u
  have hest : δ ≤ r * (B * ‖u‖ ^ 2) := calc
    δ ≤ (κ v u).re - μ * (inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)).re := hlow
    _ = r * (-(h v u).re) := by linarith only [heq]
    _ ≤ r * ‖h v u‖ := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    _ ≤ r * (B * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hpair hr.le
  apply (div_le_iff₀ hB).2
  calc
    a * δ ≤ a * (r * (B * ‖u‖ ^ 2)) := mul_le_mul_of_nonneg_left hest ha.le
    _ = r * B * (a * ‖u‖ ^ 2) := by ring
    _ ≤ r * B * μ' := mul_le_mul_of_nonneg_left hco (by positivity)
    _ = r * μ' * B := by ring

/-- The form admits a bound furnished by its Hilbert-space representative. -/
theorem exists_form_bound (h : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ) :
    ∃ B > 0, ∀ v w, ‖h v w‖ ≤ B * ‖v‖ * ‖w‖ := by
  let T := Fibre.formOperator h
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro v w
  calc
    ‖h v w‖ = ‖inner ℂ v (T w)‖ := by rw [Fibre.formOperator_inner]
    _ ≤ ‖v‖ * ‖T w‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg _)
    _ = ‖T‖ * (‖v‖ * ‖w‖) := by ring
    _ ≤ (‖T‖ + 1) * (‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (‖T‖ + 1) * ‖v‖ * ‖w‖ := by ring

/-- The axial diagonal is bounded by the Sobolev weight, also after an
arbitrary scalar shift. -/
theorem axial_symbol_weight_bound (j : Fin n) (k E : ℝ) :
    ∃ C : ℝ, ∀ m : Fin n → ℤ,
      |(2 * Real.pi * (m j : ℝ) + k) ^ 2 - E| ≤ C * weight n m := by
  let c := 2 * Real.pi
  refine ⟨2 * c ^ 2 + (2 * k ^ 2 + |E|), ?_⟩
  intro m
  have hm : |(m j : ℝ)| ≤ ‖m‖ := by
    rw [← Real.norm_eq_abs, Int.norm_cast_real]
    exact norm_le_pi_norm m j
  have hmsq : (m j : ℝ) ^ 2 ≤ ‖m‖ ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (m j : ℝ)) hm, sq_abs (m j : ℝ)]
  have hco : 0 ≤ 2 * c ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmsq hco
  have h₁ : (c * (m j : ℝ) + k) ^ 2 ≤ 2 * (c * (m j : ℝ)) ^ 2 + 2 * k ^ 2 := by
    nlinarith [sq_nonneg (c * (m j : ℝ) - k)]
  have h₂ : |(c * (m j : ℝ) + k) ^ 2 - E| ≤ (c * (m j : ℝ) + k) ^ 2 + |E| := by
    have h := abs_sub_le ((c * (m j : ℝ) + k) ^ 2) 0 E
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg (c * (m j : ℝ) + k))] at h
    exact h
  change |(c * (m j : ℝ) + k) ^ 2 - E| ≤ _
  unfold weight
  nlinarith [mul_nonneg (show 0 ≤ 2 * k ^ 2 + |E| by positivity) (sq_nonneg ‖m‖)]

/-- The slope lemma for a normalized weak eigenbranch of an affine pencil.
The Fourier diagonal hypothesis identifies the perturbing form, and the
derivative hypothesis is the Feynman--Hellmann identity. -/
theorem axial_slope_of_weak_branch (j : Fin n) (k : ℝ)
    (h κ : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ)
    (branch : ℝ → ℝ) (u : ℝ → H1Torus n)
    {a : ℝ} (ha : 0 < a)
    (hcoercive : ∀ w, a * ‖w‖ ^ 2 ≤ (h w w).re)
    (hκ : ∀ w, 0 ≤ (κ w w).re)
    (hnorm : ∀ s > 0, ‖h1TorusToL2 (u s)‖ = 1)
    (hweak : ∀ s > 0, ∀ v, h v (u s) + (s : ℂ) * κ v (u s) =
      (branch s : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 (u s)))
    (hder : ∀ s > 0, HasDerivAt branch (κ (u s) (u s)).re s)
    (hdiag : ∀ E v w, (κ v w).re - E * (inner ℂ (h1TorusToL2 v) (h1TorusToL2 w)).re =
      ∑' m, ((2 * Real.pi * (m j : ℝ) + k) ^ 2 - E) *
        (star (w.coeff m) * v.coeff m).re) :
    ∃ l ∈ axialSpectrum k, Tendsto (fun s => branch s / s) atTop (𝓝 l) := by
  let μ : ℝ → ℝ := fun r => r * branch r⁻¹
  have hvalue (s : ℝ) (hs : 0 < s) :
      branch s = (h (u s) (u s)).re + s * (κ (u s) (u s)).re := by
    have hq := congrArg Complex.re (hweak s hs (u s))
    rw [inner_self_eq_norm_sq_to_K, hnorm s hs] at hq
    simpa [Complex.add_re, Complex.mul_re] using hq.symm
  have hμnonneg (r : ℝ) (hr : 0 < r) : 0 ≤ μ r := by
    have hh := (mul_nonneg ha.le (sq_nonneg ‖u r⁻¹‖)).trans (hcoercive (u r⁻¹))
    unfold μ
    rw [hvalue r⁻¹ (inv_pos.mpr hr)]
    exact mul_nonneg hr.le (add_nonneg hh (mul_nonneg (inv_nonneg.mpr hr.le) (hκ _)))
  have hμder (r : ℝ) (hr : 0 < r) :
      HasDerivAt μ (h (u r⁻¹) (u r⁻¹)).re r := by
    have hh := (hasDerivAt_id r).mul
      ((hder r⁻¹ (inv_pos.mpr hr)).comp r (hasDerivAt_inv hr.ne'))
    have hderiv : (h (u r⁻¹) (u r⁻¹)).re =
        1 * branch r⁻¹ + r * ((κ (u r⁻¹) (u r⁻¹)).re * -(r ^ 2)⁻¹) := by
      rw [hvalue r⁻¹ (inv_pos.mpr hr)]
      field_simp [hr.ne']
      ring
    rw [hderiv]
    exact hh
  apply axial_slope_of_gap_estimate k branch hμnonneg
    (fun r hr => (hμder r hr).differentiableAt)
  · intro r hr
    rw [(hμder r hr).deriv]
    exact (mul_nonneg ha.le (sq_nonneg ‖u r⁻¹‖)).trans (hcoercive (u r⁻¹))
  · obtain ⟨B, hB, hbound⟩ := exists_form_bound h
    intro δ hδ
    refine ⟨a * δ / B, by positivity, ?_⟩
    intro r hr hgap
    let ω : (Fin n → ℤ) → ℝ := fun m => (2 * Real.pi * (m j : ℝ) + k) ^ 2
    have hg (m : Fin n → ℤ) : δ ≤ |ω m - μ r| := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hgap _ ⟨m j, rfl⟩
    obtain ⟨C, hC⟩ := axial_symbol_weight_bound j k (μ r)
    have hw (v : H1Torus n) : κ v (u r⁻¹) + (r : ℂ) * h v (u r⁻¹) =
        (μ r : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 (u r⁻¹)) := by
      have hi : (r : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hr.ne'
      calc
        _ = (r : ℂ) * (h v (u r⁻¹) + ((r⁻¹ : ℝ) : ℂ) * κ v (u r⁻¹)) := by
          rw [mul_add, ← mul_assoc _ _ (κ v (u r⁻¹)), hi, one_mul, add_comm]
        _ = _ := by rw [hweak r⁻¹ (inv_pos.mpr hr) v]; simp [μ, mul_assoc]
    exact gap_derivative_of_weakEigenpair h κ ω (u r⁻¹) hr ha hB hcoercive hbound
      (hnorm r⁻¹ (inv_pos.mpr hr)) hw (hμder r hr).deriv (fun v => hdiag (μ r) v _) hg hC

end FlatBands
