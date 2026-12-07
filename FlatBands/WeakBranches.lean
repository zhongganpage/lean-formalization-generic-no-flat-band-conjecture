import FlatBands.AnalyticBranches
import FlatBands.WeakSlope

open Filter Set
open scoped InnerProductSpace Topology

namespace FlatBands
open FourierTorus

variable {n : ℕ}

/-- A normalized weak eigenvector, using the same form domain along the path. -/
def NormalizedWeakVector
    (P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ) (s E : ℝ) (u : H1Torus n) : Prop :=
  ‖h1TorusToL2 u‖ = 1 ∧ ∀ v, P v u + (s : ℂ) * Q v u =
    (E : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)

/-- Local analytic branch data with eigenvectors in the form domain. -/
def HasLocalAnalyticWeakClusters
    (P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ) (energy : ℝ → Set ℝ) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ E ∈ energy s,
    ∃ (r δ : ℝ) (branches : Finset (ℝ → ℝ)),
      0 < r ∧ 0 < δ ∧ Ioo (s - r) (s + r) ⊆ I ∧
      (∀ g ∈ branches, IsAnalyticBranchOn energy (Ioo (s - r) (s + r)) g ∧
        ∃ u : ℝ → H1Torus n, AnalyticOnNhd ℝ u (Ioo (s - r) (s + r)) ∧
          ∀ t ∈ Ioo (s - r) (s + r), NormalizedWeakVector P Q t (g t) (u t)) ∧
      ∀ t ∈ Ioo (s - r) (s + r), ∀ e ∈ energy t, |e - E| < δ →
        ∃ g ∈ branches, e = g t

theorem HasLocalAnalyticWeakClusters.toClusters
    {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ} {energy : ℝ → Set ℝ} {I : Set ℝ}
    (h : HasLocalAnalyticWeakClusters P Q energy I) : HasLocalAnalyticClusters energy I := by
  intro s hs E hE
  obtain ⟨r, δ, gs, hr, hδ, hsub, hg, hc⟩ := h s hs E hE
  exact ⟨r, δ, gs, hr, hδ, hsub, fun f hf => (hg f hf).1, hc⟩

/-- Each analytic scalar branch inherits local normalized eigenvectors by analytic
uniqueness, even through crossings. -/
theorem HasLocalAnalyticWeakClusters.exists_eventually_normalizedWeakVector
    {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ} {energy : ℝ → Set ℝ} {I J : Set ℝ}
    (h : HasLocalAnalyticWeakClusters P Q energy I) (hJ : IsOpen J) (hJI : J ⊆ I)
    {f : ℝ → ℝ} (hf : IsAnalyticBranchOn energy J f) {s : ℝ} (hs : s ∈ J) :
    ∃ u : ℝ → H1Torus n, AnalyticAt ℝ u s ∧
      ∀ᶠ t in 𝓝 s, NormalizedWeakVector P Q t (f t) (u t) := by
  obtain ⟨r, δ, gs, hr, hδ, _, hg, hc⟩ := h s (hJI hs) (f s) (hf.2 s hs)
  have hsR : s ∈ Ioo (s - r) (s + r) := ⟨by linarith, by linarith⟩
  have hclose : ∀ᶠ t in 𝓝 s, |f t - f s| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      (hf.1 s hs).continuousAt.tendsto.eventually (Metric.ball_mem_nhds (f s) hδ)
  have hlocal : {t | t ∈ J ∧ t ∈ Ioo (s - r) (s + r) ∧ |f t - f s| < δ} ∈ 𝓝 s := by
    filter_upwards [hJ.mem_nhds hs, isOpen_Ioo.mem_nhds hsR, hclose] with t htJ htR htδ
    exact ⟨htJ, htR, htδ⟩
  obtain ⟨a, b, ⟨has, hsb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hlocal
  have hsubJ : Ioo a b ⊆ J := fun _ ht => (hab ht).1
  have hsubR : Ioo a b ⊆ Ioo (s - r) (s + r) := fun _ ht => (hab ht).2.1
  obtain ⟨g, hgm, heq⟩ := analytic_eqOn_one_of_finite (has.trans hsb) (hf.1.mono hsubJ) gs
    (fun g hm => (hg g hm).1.1.mono hsubR)
    (fun t ht => hc t (hsubR ht) (f t) (hf.2 t (hsubJ ht)) (hab ht).2.2)
  obtain ⟨u, hu, hweak⟩ := (hg g hgm).2
  refine ⟨u, hu s hsR, ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo a b from ⟨has, hsb⟩)] with t ht
  rw [heq ht]
  exact hweak t (hsubR ht)

/-- The weak Feynman--Hellmann identity for a scalar branch selected from a
local analytic eigenpair cluster. -/
theorem HasLocalAnalyticWeakClusters.derivative_weak_vector
    {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ} {energy : ℝ → Set ℝ} {I J : Set ℝ}
    (h : HasLocalAnalyticWeakClusters P Q energy I) (hJ : IsOpen J) (hJI : J ⊆ I)
    (hP : ∀ x y, P x y = star (P y x)) (hQ : ∀ x y, Q x y = star (Q y x))
    {f : ℝ → ℝ} (hf : IsAnalyticBranchOn energy J f) {s : ℝ} (hs : s ∈ J) :
    ∃ u : H1Torus n, NormalizedWeakVector P Q s (f s) u ∧ HasDerivAt f (Q u u).re s := by
  obtain ⟨u, hu, hlocal⟩ := h.exists_eventually_normalizedWeakVector hJ hJI hf hs
  exact ⟨u s, hlocal.self_of_nhds,
    hasDerivAt_of_normalized_embedded_eigenpair h1TorusToL2 P Q hP hQ
      hu.differentiableAt.hasDerivAt (hlocal.mono fun _ h => h.2) (hlocal.mono fun _ h => h.1)⟩

/-- A coercive form at the base parameter bounds derivatives along the whole
part of an affine branch to its right. -/
theorem affine_branch_derivative_bounds
    {P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ} {f : ℝ → ℝ} {s base : ℝ}
    (hP : ∀ u, 0 ≤ (P u u + (base : ℂ) * Q u u).re)
    (hQ : ∀ u, 0 ≤ (Q u u).re) {u : H1Torus n}
    (hu : NormalizedWeakVector P Q s (f s) u) (hder : HasDerivAt f (Q u u).re s) :
    0 ≤ deriv f s ∧ (s - base) * deriv f s ≤ f s := by
  have h := congrArg Complex.re (hu.2 u)
  rw [inner_self_eq_norm_sq_to_K, hu.1] at h
  simp [Complex.add_re, Complex.mul_re] at h
  have h' := hP u
  simp [Complex.add_re, Complex.mul_re] at h'
  rw [hder.deriv]
  exact ⟨hQ u, by nlinarith only [h, h']⟩

/-- Rebase a branch on a right ray at any coercive parameter on that ray.
Translation of the parameter leaves the limit of the slope unchanged. -/
theorem axial_slope_of_weak_branch_on_ray (j : Fin n) (k : ℝ)
    (P Q : H1Torus n →L⋆[ℂ] H1Torus n →L[ℂ] ℂ) (f : ℝ → ℝ) {c a : ℝ}
    (ha : 0 < a) (hP : ∀ u, a * ‖u‖ ^ 2 ≤ (P u u + (c : ℂ) * Q u u).re)
    (hQ : ∀ u, 0 ≤ (Q u u).re)
    (hw : ∀ t > c, ∃ u, NormalizedWeakVector P Q t (f t) u ∧ HasDerivAt f (Q u u).re t)
    (hdiag : ∀ E v u, (Q v u).re - E * (inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)).re =
      ∑' m, ((2 * Real.pi * (m j : ℝ) + k) ^ 2 - E) * (star (u.coeff m) * v.coeff m).re) :
    ∃ l ∈ axialSpectrum k, Tendsto (fun t => f t / t) atTop (𝓝 l) := by
  classical
  let F (s : ℝ) := f (s + c)
  let h := P + (c : ℂ) • Q
  let u (s : ℝ) := if hs : 0 < s then (hw (s + c) (by linarith)).choose else 0
  have hu (s : ℝ) (hs : 0 < s) : NormalizedWeakVector P Q (s + c) (F s) (u s) ∧
      HasDerivAt f (Q (u s) (u s)).re (s + c) := by
    simpa only [u, dif_pos hs] using (hw (s + c) (by linarith)).choose_spec
  have hweak (s : ℝ) (hs : 0 < s) (v : H1Torus n) :
      h v (u s) + (s : ℂ) * Q v (u s) = (F s : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 (u s)) := by
    rw [← (hu s hs).1.2 v]
    simp only [h, add_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_add]
    ring
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt F (Q (u s) (u s)).re s := by
    simpa only [F, Function.comp_def, id, mul_one] using
      ((hu s hs).2.comp s ((hasDerivAt_id s).add_const c))
  obtain ⟨l, hl, hlim⟩ := axial_slope_of_weak_branch j k h Q F u ha
    (by simpa only [h, add_apply, smul_apply, smul_eq_mul]
      using hP) hQ (fun s hs => (hu s hs).1.1) hweak hd hdiag
  have hshift : Tendsto (fun t : ℝ => t - c) atTop atTop :=
    by simpa only [sub_eq_add_neg, id] using tendsto_atTop_add_const_right _ (-c) tendsto_id
  have hshifted : Tendsto (fun t => f t / (t - c)) atTop (𝓝 l) := by
    simpa only [Function.comp_def, F, sub_add_cancel] using hlim.comp hshift
  have hone : Tendsto (fun t : ℝ => 1 - c / t) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.const_mul c)
  refine ⟨l, hl, ?_⟩
  have hmult := hshifted.mul hone
  rw [mul_one] at hmult
  apply hmult.congr'
  filter_upwards [eventually_gt_atTop (max c 0)] with t ht
  have ht0 := (le_max_right c 0).trans_lt ht
  have htc := (le_max_left c 0).trans_lt ht
  field_simp [ht0.ne', (sub_pos.mpr htc).ne']

end FlatBands
