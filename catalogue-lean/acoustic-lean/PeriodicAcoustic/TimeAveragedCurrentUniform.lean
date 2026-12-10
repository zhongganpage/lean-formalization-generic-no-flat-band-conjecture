import PeriodicAcoustic.TimeAveragedCurrent
import PeriodicAcoustic.AffineRellichInputs
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open scoped Topology InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic

private theorem weakForm_eq_shiftedGradients (A : Field) (hA : BoundedField A)
    (k : Phase) (v u : formGraph 0) :
    weakForm A (fibreChart k v) (fibreChart k u) =
      ∑ i, ∑ j, inner ℂ (shiftedFormGrad k i v)
        (fieldEntryCLM A hA i j (shiftedFormGrad k j u)) := by
  have h := inner_formPencil A hA 0 k v u
  rw [inner_formPencil_physical, ← chart_apply, ← chart_apply] at h
  simpa using h

private theorem hasDerivAt_shiftedFormGrad_line (k d : Phase) (i : Fin 3) (u : formGraph 0) :
    HasDerivAt (fun s : ℝ => shiftedFormGrad (k + s • d) i u)
      ((d i : ℂ) • formGraphValue 0 u) 0 := by
  have h : HasDerivAt (fun s : ℝ => k i + s * d i) (d i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (k i)
  simpa only [shiftedFormGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_apply, smul_apply] using
      (h.ofReal_comp.smul_const (formGraphValue 0 u)).const_add (formGraphGrad 0 i u)

/-- The derivative of the actual weak form is the sum of its two first-order
gradient terms, with no differentiation of the coefficient tensor. -/
theorem hasDerivAt_weakForm_along_direction (A : Field) (hA : BoundedField A)
    (k d : Phase) (v u : formGraph 0) :
    HasDerivAt (fun s : ℝ => weakForm A (fibreChart (k + s • d) v) (fibreChart (k + s • d) u))
      (∑ i, ∑ j,
        (inner ℂ (shiftedFormGrad k i v) (fieldEntryCLM A hA i j ((d j : ℂ) • formGraphValue 0 u)) +
          inner ℂ ((d i : ℂ) • formGraphValue 0 v) (fieldEntryCLM A hA i j (shiftedFormGrad k j u)))) 0 := by
  simp_rw [weakForm_eq_shiftedGradients A hA]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h₁ := hasDerivAt_shiftedFormGrad_line k d i v
  have h₂ := ((fieldEntryCLM A hA i j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_shiftedFormGrad_line k d j u)
  simpa using h₁.inner ℂ h₂

private theorem chart_grad_eq_shiftedFormGrad (k : Phase) (u : formGraph 0) (j : Fin 3) :
    (fibreChart k u).grad j = shiftedFormGrad k j u := by
  rw [chart_apply]
  change formGraphGrad k j (formGraphShift 0 k u) = _
  simp [formGraphGrad_shift, shiftedFormGrad]

private theorem shiftedFormGrad_norm_sq_le_energy (A : Field) (hA : BoundedField A)
    {a : ℝ} (hell : RealElliptic A a) (ha : 0 ≤ a) (k : Phase) (u : formGraph 0) (j : Fin 3) :
    a * ‖shiftedFormGrad k j u‖ ^ 2 ≤ (weakForm A (fibreChart k u) (fibreChart k u)).re := by
  have h := weakForm_floor hA hell (fibreChart k u)
  rw [kinetic, (gradient_parseval k _ (fibreChart k u).grad (fibreChart k u).grad_coeff).tsum_eq] at h
  simp_rw [← mass_fourierCoeff, mass_eq_norm] at h
  simp_rw [chart_grad_eq_shiftedFormGrad k u] at h
  exact (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖shiftedFormGrad k i u‖) (Finset.mem_univ j)) ha).trans h

/-- An elliptically bounded scaled gradient yields a uniform mass norm bound
for the physical weak directional current pairing. -/
theorem norm_scaled_weakForm_directional_derivative_le
    (A : Field) (hA : BoundedField A) (k d : Phase) (hd : ∀ j, |d j| ≤ 1)
    (v u : formGraph 0) {h L₁ L₂ : ℝ} (hh : 0 ≤ h)
    (hv : ∀ j, h * ‖shiftedFormGrad k j v‖ ≤ L₁ * ‖formGraphValue 0 v‖)
    (hu : ∀ j, h * ‖shiftedFormGrad k j u‖ ≤ L₂ * ‖formGraphValue 0 u‖) :
    ‖(h : ℂ) * deriv (fun s : ℝ => weakForm A (fibreChart (k + s • d) v)
      (fibreChart (k + s • d) u)) 0‖ ≤
      tensorNormSum A hA * (L₁ + L₂) * ‖formGraphValue 0 v‖ * ‖formGraphValue 0 u‖ := by
  rw [(hasDerivAt_weakForm_along_direction A hA k d v u).deriv]
  simp_rw [Finset.mul_sum]
  unfold tensorNormSum
  simp_rw [Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [mul_add]
  let M := fieldEntryCLM A hA i j
  let m := ‖M‖
  let Fv := ‖formGraphValue 0 v‖
  let Fu := ‖formGraphValue 0 u‖
  have hrs (l : Fin 3) (w : CellL2) : ‖(d l : ℂ) • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd l)
  have hT₁ : ‖(h : ℂ) * inner ℂ (shiftedFormGrad k i v) (M ((d j : ℂ) • formGraphValue 0 u))‖ ≤
      m * L₁ * Fv * Fu := calc
    ‖(h : ℂ) * inner ℂ (shiftedFormGrad k i v) (M ((d j : ℂ) • formGraphValue 0 u))‖ ≤
      h * (‖shiftedFormGrad k i v‖ * ‖M ((d j : ℂ) • formGraphValue 0 u)‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hh
    _ ≤ h * (‖shiftedFormGrad k i v‖ * (m * Fu)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hrs j _) (norm_nonneg _))) (norm_nonneg _)) hh
    _ = m * (h * ‖shiftedFormGrad k i v‖) * Fu := by ring
    _ ≤ m * (L₁ * Fv) * Fu :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
  have hT₂ : ‖(h : ℂ) * inner ℂ ((d i : ℂ) • formGraphValue 0 v) (M (shiftedFormGrad k j u))‖ ≤
      m * L₂ * Fv * Fu := calc
    ‖(h : ℂ) * inner ℂ ((d i : ℂ) • formGraphValue 0 v) (M (shiftedFormGrad k j u))‖ ≤
      h * (‖(d i : ℂ) • formGraphValue 0 v‖ * ‖M (shiftedFormGrad k j u)‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hh
    _ ≤ h * (Fv * (m * ‖shiftedFormGrad k j u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hrs i _) (M.le_opNorm _) (norm_nonneg _)
        (norm_nonneg _)) hh
    _ = m * (h * ‖shiftedFormGrad k j u‖) * Fv := by ring
    _ ≤ m * (L₂ * Fu) * Fv :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
  exact (norm_add_le _ _).trans ((add_le_add hT₁ hT₂).trans_eq (by ring))

private theorem shiftedFormGrad_scaled_le_of_energy (A : Field) (hA : BoundedField A)
    {a : ℝ} (hell : RealElliptic A a) (ha : 0 < a) (k : Phase) (u : formGraph 0)
    {h M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hQ : h ^ 2 * (weakForm A (fibreChart k u) (fibreChart k u)).re ≤
      M * ‖formGraphValue 0 u‖ ^ 2) (j : Fin 3) :
    h * ‖shiftedFormGrad k j u‖ ≤ Real.sqrt (M / a) * ‖formGraphValue 0 u‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hM ha.le)]
  calc
    h ^ 2 * ‖shiftedFormGrad k j u‖ ^ 2 ≤ (M * ‖formGraphValue 0 u‖ ^ 2) / a := by
      apply (le_div_iff₀ ha).mpr
      rw [show h ^ 2 * ‖shiftedFormGrad k j u‖ ^ 2 * a =
        h ^ 2 * (a * ‖shiftedFormGrad k j u‖ ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left
        (shiftedFormGrad_norm_sq_le_energy A hA hell ha.le k u j) (sq_nonneg h)).trans hQ
    _ = _ := by ring

private theorem weakForm_graph_sum_right (A : Field) (hA : BoundedField A)
    (k : Phase) (v : formGraph 0) {ι : Type*} (S : Finset ι) (c : ι → ℂ) (u : ι → formGraph 0) :
    weakForm A (fibreChart k v) (fibreChart k (∑ i ∈ S, c i • u i)) =
      ∑ i ∈ S, c i * weakForm A (fibreChart k v) (fibreChart k (u i)) := by
  let L := (innerSL ℂ v).comp (formPencil A hA 0 k)
  have h (w : formGraph 0) : L w = weakForm A (fibreChart k v) (fibreChart k w) := by
    change inner ℂ v (formPencil A hA 0 k w) = _
    rw [inner_formPencil_physical, ← chart_apply, ← chart_apply]
    simp
  simp [← h, map_sum, map_smul, smul_eq_mul]

private theorem weakForm_graph_sum_left (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i j, A x i j = A x j i) (k : Phase) (v : formGraph 0)
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (u : ι → formGraph 0) :
    weakForm A (fibreChart k (∑ i ∈ S, c i • u i)) (fibreChart k v) =
      ∑ i ∈ S, conj (c i) * weakForm A (fibreChart k (u i)) (fibreChart k v) := by
  rw [← Inertia.weakForm_conjugate hsym, weakForm_graph_sum_right A hA]
  simp only [map_sum, map_mul, Inertia.weakForm_conjugate hsym]

private theorem weakEigenpair_graph (A : Field) (hA : BoundedField A)
    (k : Phase) (E : ℝ) (v u : formGraph 0) (hu : formPencil A hA E k u = 0) :
    weakForm A (fibreChart k v) (fibreChart k u) =
      (E : ℂ) * inner ℂ (formGraphValue 0 v) (formGraphValue 0 u) := by
  have hp := inner_formPencil_physical A hA E k v u
  rw [← chart_apply, ← chart_apply, hu, inner_zero_right] at hp
  exact sub_eq_zero.mp hp.symm

private theorem re_conj_mul_eq_norm_sq (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- On a fixed scaled energy window the localized physical current is
uniformly bounded as an operator on the scaled energy-one states. -/
theorem norm_localizedWeakCurrent_le_uniform
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k d : Phase)
    (hd : ∀ j, |d j| ≤ 1) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M) (hE : h ^ 2 * E = 1)
    {ι : Type*} (b : HilbertBasis ι ℂ CellL2) (e : ι → ℝ) (u : ι → formGraph 0)
    (hu : ∀ i, formGraphValue 0 (u i) = b i ∧ formPencil A hA (e i) k (u i) = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, h ^ 2 * e i ≤ M)
    (v : (formPencil A hA E k).ker) :
    ‖localizedWeakCurrent A b u S k d h v‖ ≤
      tensorNormSum A hA * (Real.sqrt (M / a) + Real.sqrt (1 / a)) * ‖formGraphValue 0 v‖ := by
  let c (i : ι) : ℂ := (h : ℂ) * deriv (fun s : ℝ => weakForm A
    (fibreChart (k + s • d) (u i)) (fibreChart (k + s • d) v)) 0
  let f := localizedWeakCurrent A b u S k d h v
  let w : formGraph 0 := ∑ i ∈ S, c i • u i
  have hf : f = ∑ i ∈ S, c i • b i := rfl
  have hw : formGraphValue 0 w = f := by
    simp only [w, map_sum, map_smul, hu, hf]
  have hnorm : ‖f‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hf, b.orthonormal.inner_sum]
    change (∑ i ∈ S, conj (c i) * c i).re = _
    simp only [Complex.re_sum, re_conj_mul_eq_norm_sq]
  have hQw : h ^ 2 * (weakForm A (fibreChart k w) (fibreChart k w)).re ≤
      M * ‖formGraphValue 0 w‖ ^ 2 := by
    rw [show weakForm A (fibreChart k w) (fibreChart k w) =
      ∑ i ∈ S, (e i : ℂ) * (conj (c i) * c i) from ?_,
      Complex.re_sum, hw, hnorm]
    · simp_rw [Complex.re_ofReal_mul, re_conj_mul_eq_norm_sq, Finset.mul_sum, ← mul_assoc]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hS i hi) (sq_nonneg _)
    · rw [show fibreChart k w = fibreChart k (∑ i ∈ S, c i • u i) from rfl,
        weakForm_graph_sum_right A hA]
      apply Finset.sum_congr rfl
      intro i hi
      have hfinner : inner ℂ (b i) f = c i := by
        rw [hf, b.orthonormal.inner_right_sum c hi]
      have hfi : inner ℂ f (b i) = conj (c i) :=
        (inner_conj_symm f (b i)).symm.trans (congrArg (starRingEnd ℂ) hfinner)
      rw [weakEigenpair_graph A hA k (e i) w (u i) (hu i).2, hw, (hu i).1, hfi]
      ring
  have hQv : h ^ 2 * (weakForm A (fibreChart k v) (fibreChart k v)).re ≤
      (1 : ℝ) * ‖formGraphValue 0 v‖ ^ 2 := by
    rw [weakEigenpair_graph A hA k E v v v.property, inner_self_eq_norm_sq_to_K,
      Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, RCLike.re_ofReal_pow, ← mul_assoc, hE]
  have hDeriv : HasDerivAt (fun s : ℝ => weakForm A (fibreChart (k + s • d) w)
      (fibreChart (k + s • d) v))
      (∑ i ∈ S, conj (c i) * deriv (fun s : ℝ => weakForm A
        (fibreChart (k + s • d) (u i)) (fibreChart (k + s • d) v)) 0) 0 := by
    simp_rw [show w = ∑ i ∈ S, c i • u i from rfl, weakForm_graph_sum_left A hA hsym]
    apply HasDerivAt.fun_sum
    intro i _
    exact ((hasDerivAt_weakForm_along_direction A hA k d (u i) v).differentiableAt.hasDerivAt).const_mul _
  have hPair : (h : ℂ) * deriv (fun s : ℝ => weakForm A (fibreChart (k + s • d) w)
      (fibreChart (k + s • d) v)) 0 = inner ℂ f f := by
    rw [hDeriv.deriv, Finset.mul_sum, hf, b.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    ring
  have hB := norm_scaled_weakForm_directional_derivative_le A hA k d hd w v hh.le
    (shiftedFormGrad_scaled_le_of_energy A hA hell ha k w hh.le hM hQw)
    (shiftedFormGrad_scaled_le_of_energy A hA hell ha k v hh.le zero_le_one hQv)
  rw [hPair, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), hw] at hB
  by_cases hf0 : ‖f‖ = 0
  · rw [show ‖localizedWeakCurrent A b u S k d h v‖ = ‖f‖ from rfl, hf0]
    have hN : 0 ≤ tensorNormSum A hA := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
    positivity
  · change ‖f‖ ≤ _
    apply le_of_mul_le_mul_left (a := ‖f‖) _ (lt_of_le_of_ne (norm_nonneg _) (fun h => hf0 h.symm))
    linear_combination (norm := ring_nf) hB
    norm_num

/-- For fixed scaled localization width, the prefactor of the actual quantum
gap bound is independent of the energy scale and averaging time. -/
theorem physical_localizedWeakCurrent_average_bound_uniform
    (A : Field) (hA : BoundedField A) (hsym : ∀ x i j, A x i j = A x j i)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a) (E : ℝ) (k : Phase)
    {h T δ M : ℝ} (hh : 0 < h) (hT : 0 < T) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hE : h ^ 2 * E = 1)
    (hgap : ∀ e, Present A k e → h ^ 2 * e ≠ 1 → δ ≤ |h ^ 2 * e - 1|)
    (D : Fin 3 → Phase) (hD : ∀ i j, |D i j| ≤ 1)
    (hr : ∀ j : Fin 3, ∀ᶠ s : ℝ in 𝓝[≠] 0,
      Module.finrank ℂ (formPencil A hA E k).ker ≤
        Module.finrank ℂ (formPencil A hA E (k + s • D j)).ker)
    {ι : Type*} (b : HilbertBasis ι ℂ CellL2) (e : ι → ℝ) (u : ι → formGraph 0)
    (hu : ∀ i, formGraphValue 0 (u i) = b i ∧ formPencil A hA (e i) k (u i) = 0)
    (S : Finset ι) (hS : ∀ i ∈ S, h ^ 2 * e i ≤ M) (v : (formPencil A hA E k).ker) :
    ∑ j : Fin 3, ‖timeAveragedCurrent b (fun i => h ^ 2 * e i) h T hT
      (localizedWeakCurrent A b u S k (D j) h v)‖ ^ 2 ≤
    12 * (tensorNormSum A hA * (Real.sqrt (M / a) + Real.sqrt (1 / a))) ^ 2 *
      (h / (T * δ)) ^ 2 * ‖formGraphValue 0 v‖ ^ 2 := by
  let C := tensorNormSum A hA * (Real.sqrt (M / a) + Real.sqrt (1 / a))
  calc
    _ ≤ 4 * (h / (T * δ)) ^ 2 * ∑ j : Fin 3, ‖localizedWeakCurrent A b u S k (D j) h v‖ ^ 2 :=
      physical_localizedWeakCurrent_average_bound A hA hsym a ha hell E k hh hT hδ hE hgap
        D hr b e u hu S v
    _ ≤ 4 * (h / (T * δ)) ^ 2 * ∑ _ : Fin 3, (C * ‖formGraphValue 0 v‖) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      exact norm_localizedWeakCurrent_le_uniform A hA hsym ha hell E k (D j) (hD j) hh hM hE
        b e u hu S hS v
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, C]
      ring

end PeriodicAcoustic
