import FlatBands.TorusFibre

/-!
# The physical weak eigenvalue graph of a one-entry perturbation
-/

noncomputable section

open Set Filter MeasureTheory
open UnitAddTorus
open scoped BigOperators NNReal ComplexConjugate MeasureTheory InnerProductSpace

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

namespace FlatBands.TorusFibre

open FourierTorus

variable {n : ℕ}

private def pointEnergy (D : Coefficients n) (j₀ : Fin n) (s : ℝ)
    (x : T n) (ξ : Fin n → ℂ) : ℝ :=
  ∑ p : Fin n × Fin n,
    (inner ℂ (ξ p.1) ((D.A p.1 p.2 x + if p = (j₀, j₀) then (s : ℂ) else 0) * ξ p.2)).re

/-- The usual pointwise ellipticity condition tested on real vectors. -/
def RealElliptic (D : Coefficients n) (j₀ : Fin n) (s a : ℝ) : Prop :=
  ∀ᵐ x : T n, ∀ ξ : Fin n → ℝ,
    a * (∑ j, ξ j ^ 2) ≤
      ∑ p : Fin n × Fin n,
        ((D.A p.1 p.2 x).re + if p = (j₀, j₀) then s else 0) * (ξ p.1 * ξ p.2)

/-- The real coefficient hypothesis justifies ellipticity on complex test vectors. -/
lemma elliptic_of_realElliptic (D : Coefficients n) (j₀ : Fin n) (s a : ℝ)
    (he : RealElliptic D j₀ s a) : Elliptic D j₀ s a := by
  have hr : ∀ᵐ x : T n, ∀ p : Fin n × Fin n,
      conj (D.A p.1 p.2 x) = D.A p.1 p.2 x :=
    Filter.eventually_all.2 (fun p => D.realA p.1 p.2)
  filter_upwards [he, hr] with x hx hA
  intro ξ
  let c (p : Fin n × Fin n) := D.A p.1 p.2 x + if p = (j₀, j₀) then (s : ℂ) else 0
  let d (p : Fin n × Fin n) := (D.A p.1 p.2 x).re + if p = (j₀, j₀) then s else 0
  have hcre (p : Fin n × Fin n) : (c p).re = d p := by
    by_cases hp : p = (j₀, j₀) <;> simp [c, d, hp]
  have hcim (p : Fin n × Fin n) : (c p).im = 0 := by
    have h := congrArg Complex.im (hA p)
    simp only [Complex.conj_im] at h
    have hzero : (D.A p.1 p.2 x).im = 0 := by linarith
    have hs : (if p = (j₀, j₀) then (s : ℂ) else 0).im = 0 := by
      split_ifs <;> simp
    simp only [c, Complex.add_im, hzero, hs, add_zero]
  have hnorm (j : Fin n) : ‖ξ j‖ ^ 2 = (ξ j).re ^ 2 + (ξ j).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpair (p : Fin n × Fin n) :
      (inner ℂ (ξ p.1) (c p * ξ p.2)).re =
        d p * ((ξ p.1).re * (ξ p.2).re) + d p * ((ξ p.1).im * (ξ p.2).im) := by
    rw [show inner ℂ (ξ p.1) (c p * ξ p.2) = conj (ξ p.1) * (c p * ξ p.2) by
      simp [mul_comm]]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hcre, hcim, zero_mul, sub_zero]
    ring
  change a * (∑ j, ‖ξ j‖ ^ 2) ≤ ∑ p, (inner ℂ (ξ p.1) (c p * ξ p.2)).re
  simp only [hnorm, hpair, Finset.sum_add_distrib, mul_add]
  exact add_le_add (hx (fun j => (ξ j).re)) (hx (fun j => (ξ j).im))

private lemma pointEnergy_sub (D : Coefficients n) (j₀ : Fin n) (s t : ℝ)
    (x : T n) (ξ : Fin n → ℂ) :
    pointEnergy D j₀ s x ξ = pointEnergy D j₀ t x ξ + (s - t) * ‖ξ j₀‖ ^ 2 := by
  have hp (p : Fin n × Fin n) :
      D.A p.1 p.2 x + (if p = (j₀, j₀) then (s : ℂ) else 0) =
        (D.A p.1 p.2 x + if p = (j₀, j₀) then (t : ℂ) else 0) +
          if p = (j₀, j₀) then ((s - t : ℝ) : ℂ) else 0 := by
    split_ifs <;> push_cast <;> ring
  simp only [pointEnergy, hp, add_mul, inner_add_right, Complex.add_re, Finset.sum_add_distrib]
  congr 1
  calc
    _ = ∑ p : Fin n × Fin n, if p = (j₀, j₀) then (s - t) * ‖ξ j₀‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs with h
      · subst p
        rw [show ((s - t : ℝ) : ℂ) * ξ j₀ = ((s - t : ℝ) : ℂ) • ξ j₀ from rfl,
          inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      · simp
    _ = _ := by simp

/-- The admissible interval consists of real parameters with strictly positive ellipticity. -/
def admissible (D : Coefficients n) (j₀ : Fin n) : Set ℝ :=
  {s | ∃ a > 0, Elliptic D j₀ s a}

lemma elliptic_of_le_parameter (D : Coefficients n) (j₀ : Fin n)
    {t s a : ℝ} (hts : t ≤ s) (ht : Elliptic D j₀ t a) : Elliptic D j₀ s a := by
  filter_upwards [ht] with x hx
  intro ξ
  change a * (∑ j, ‖ξ j‖ ^ 2) ≤ pointEnergy D j₀ s x ξ
  rw [pointEnergy_sub D j₀ s t]
  exact (hx ξ).trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hts) (sq_nonneg _)))

lemma elliptic_of_perturbation (D : Coefficients n) (j₀ : Fin n)
    {t s a : ℝ} (ht : Elliptic D j₀ t a) : Elliptic D j₀ s (a - |s - t|) := by
  filter_upwards [ht] with x hx
  intro ξ
  change (a - |s - t|) * (∑ j, ‖ξ j‖ ^ 2) ≤ pointEnergy D j₀ s x ξ
  rw [pointEnergy_sub D j₀ s t]
  have haxis : ‖ξ j₀‖ ^ 2 ≤ ∑ j, ‖ξ j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖ξ j‖) (Finset.mem_univ j₀)
  have h₁ := mul_le_mul_of_nonneg_left haxis (abs_nonneg (s - t))
  have h₂ := mul_le_mul_of_nonneg_right (neg_abs_le (s - t)) (sq_nonneg ‖ξ j₀‖)
  have hx' : a * (∑ j, ‖ξ j‖ ^ 2) ≤ pointEnergy D j₀ t x ξ := hx ξ
  linarith only [h₁, h₂, hx']

lemma admissible_isUpperSet (D : Coefficients n) (j₀ : Fin n) :
    IsUpperSet (admissible D j₀) := by
  intro t s hts ht
  obtain ⟨a, ha, he⟩ := ht
  exact ⟨a, ha, elliptic_of_le_parameter D j₀ hts he⟩

lemma admissible_ordConnected (D : Coefficients n) (j₀ : Fin n) :
    (admissible D j₀).OrdConnected :=
  (admissible_isUpperSet D j₀).ordConnected

lemma admissible_isOpen (D : Coefficients n) (j₀ : Fin n) : IsOpen (admissible D j₀) := by
  rw [Metric.isOpen_iff]
  intro t ht
  obtain ⟨a, ha, he⟩ := ht
  refine ⟨a, ha, ?_⟩
  intro s hs
  have hdist : |s - t| < a := by simpa [Real.dist_eq] using hs
  exact ⟨a - |s - t|, sub_pos.mpr hdist, elliptic_of_perturbation D j₀ he⟩

lemma zero_mem_admissible (D : Coefficients n) (j₀ : Fin n)
    {a : ℝ} (ha : 0 < a) (he : Elliptic D j₀ 0 a) : 0 ∈ admissible D j₀ :=
  ⟨a, ha, he⟩

/-- The real energies of the physical weak Bloch problem, with no auxiliary shift. -/
def weakEnergies (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (s : ℝ) : Set ℝ :=
  {E | ∃ u : H1Torus n, u ≠ 0 ∧ ∀ v : H1Torus n,
    shiftedBlochForm D k j₀ 0 (s : ℂ) v u =
      (E : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)}

private lemma shiftedForm_apply (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s : ℝ) (v u : H1Torus n) :
    shiftedBlochForm D k j₀ M (s : ℂ) v u =
      shiftedBlochForm D k j₀ 0 (s : ℂ) v u +
        (M : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u) := by
  simp [shiftedBlochForm, massForm, smul_eq_mul]

lemma mem_weakEnergies_iff_shifted (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s E : ℝ) :
    E ∈ weakEnergies D k j₀ s ↔
      ∃ u : H1Torus n, u ≠ 0 ∧ ∀ v : H1Torus n,
        shiftedBlochForm D k j₀ M (s : ℂ) v u =
          ((E + M : ℝ) : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u) := by
  simp only [weakEnergies, Set.mem_ofPred_eq, shiftedForm_apply D k j₀ M,
    Complex.ofReal_add, add_mul, add_right_cancel_iff]

private lemma elliptic_mono (D : Coefficients n) (j₀ : Fin n) (s : ℝ)
    {a b : ℝ} (hab : a ≤ b) (he : Elliptic D j₀ s b) : Elliptic D j₀ s a := by
  filter_upwards [he] with x hx
  intro ξ
  exact (mul_le_mul_of_nonneg_right hab (Finset.sum_nonneg (fun j _ => sq_nonneg ‖ξ j‖))).trans (hx ξ)

/-- A single physical mass shift works throughout the admissible interval. -/
def commonMassShift (D : Coefficients n) : ℝ := (D.boundV : ℝ) + 1

lemma exists_coercive_commonMassShift (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    {s : ℝ} (hs : s ∈ admissible D j₀) :
    ∃ a > 0, ∀ u : H1Torus n,
      a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ (commonMassShift D) (s : ℂ) u u).re := by
  obtain ⟨a, ha, he⟩ := hs
  let b : ℝ := 1 + 2 * ∑ j : Fin n, k j ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let a' := min a (2 / b)
  have ha' : 0 < a' := lt_min ha (div_pos (by norm_num) hb)
  have hbound : (a' / 2) * b ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right a (2 / b)) hb.le
    rw [div_mul_cancel₀ _ hb.ne'] at h
    change a' * b ≤ 2 at h
    linarith
  have hM : (D.boundV : ℝ) + (a' / 2) * b ≤ commonMassShift D := by
    unfold commonMassShift
    linarith only [hbound]
  refine ⟨a' / 2, by positivity, ?_⟩
  exact shiftedBlochForm_coercive D k j₀ (commonMassShift D) s a' ha'
    (elliptic_mono D j₀ s (min_le_left _ _) he) hM

/-- The weak graph is the normalized compact resolvent graph, including at zero shifted energy. -/
lemma mem_weakEnergies_iff_resolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (s E : ℝ) (hs : s ∈ admissible D j₀) :
    E ∈ weakEnergies D k j₀ s ↔
      ∃ v : L2T n, v ≠ 0 ∧
        (((E + commonMassShift D : ℝ) : ℂ)) • fibreResolvent D k j₀ (commonMassShift D) s v = v := by
  obtain ⟨a, ha, hc⟩ := exists_coercive_commonMassShift D k j₀ hs
  let M := commonMassShift D
  let B := fibreFormEquiv D k j₀ M s a ha hc
  let J := h1TorusToL2 (n := n)
  let e := ((E + M : ℝ) : ℂ)
  have hJ : Function.Injective J := h1TorusToL2_injective n
  have hEq (u : H1Torus n) :
      Fibre.IsWeakEigenpair J B.toContinuousLinearMap u e ↔
        u ≠ 0 ∧ ∀ v : H1Torus n, shiftedBlochForm D k j₀ M (s : ℂ) v u = e * inner ℂ (J v) (J u) := by
    rw [show B.toContinuousLinearMap = Fibre.formOperator (shiftedBlochForm D k j₀ M (s : ℂ))
      by simp [B, fibreFormEquiv], Fibre.isWeakEigenpair_formOperator_iff]
  rw [mem_weakEnergies_iff_shifted D k j₀ M, fibreResolvent_eq_weakResolvent D k j₀ M s a ha hc]
  change (∃ u, u ≠ 0 ∧ ∀ v, shiftedBlochForm D k j₀ M (s : ℂ) v u = e * inner ℂ (J v) (J u)) ↔
    ∃ v, v ≠ 0 ∧ e • Fibre.weakResolvent J B v = v
  simp_rw [← hEq]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨J u, fun h => hu (hJ (by simpa [J] using h)), ?_⟩
    change B u = e • J.adjoint (J u) at he
    have he' := congrArg B.symm he
    change B.symm (B u) = _ at he'
    rw [ContinuousLinearEquiv.symm_apply_apply, map_smul] at he'
    simpa only [Fibre.weakResolvent_apply, map_smul] using congrArg J he'.symm
  · rintro ⟨v, hv, he⟩
    let u := e • B.symm (J.adjoint v)
    have hJu : J u = v := by simpa only [u, Fibre.weakResolvent_apply, map_smul] using he
    refine ⟨u, fun h => hv (by simpa [h] using hJu.symm), ?_⟩
    change B u = e • J.adjoint (J u)
    rw [hJu]
    simp only [u, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- The weak spectral graph is closed relative to the admissible parameter interval. -/
lemma isClosed_weakEnergyGraph (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) :
    IsClosed {p : admissible D j₀ × ℝ | p.2 ∈ weakEnergies D k j₀ p.1.val} := by
  let R : admissible D j₀ → L2T n →L[ℂ] L2T n :=
    fun s => fibreResolvent D k j₀ (commonMassShift D) (s.val : ℂ)
  have hR : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨a, ha, hc⟩ := exists_coercive_commonMassShift D k j₀ s.property
    have hparam : ContinuousAt (Complex.ofReal ∘ Subtype.val : admissible D j₀ → ℂ) s :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp' (f := (Complex.ofReal ∘ Subtype.val : admissible D j₀ → ℂ))
      (analyticAt_fibreResolvent D k j₀ (commonMassShift D) s.val a ha hc).continuousAt hparam
  have h := Fibre.isClosed_resolventEnergyGraph R hR
    (fun s => isCompactOperator_fibreResolvent D k j₀ (commonMassShift D) (s.val : ℂ))
    (commonMassShift D)
  convert h using 1
  ext p
  exact mem_weakEnergies_iff_resolvent D k j₀ p.1.val p.2 p.1.property

lemma isClosed_shiftedWeakEnergyGraph (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M : ℝ) :
    IsClosed {p : admissible D j₀ × ℝ | p.2 - M ∈ weakEnergies D k j₀ p.1.val} :=
  (isClosed_weakEnergyGraph D k j₀).preimage
    (continuous_fst.prodMk (continuous_snd.sub continuous_const))

end FlatBands.TorusFibre
