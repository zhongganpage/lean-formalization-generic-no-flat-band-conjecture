import FlatBands.TorusClusters

/-!
# Compact resolvents for affine forms on the periodic Sobolev space

The coercive form hypotheses in this file allow an auxiliary mass term to
be included in either coefficient of the affine pencil.
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace FlatBands.AffineFibre

open FourierTorus

variable {n : ℕ}

abbrev Form (n : ℕ) := TorusFibre.Form n

/-- A real parameter is regular when the form is Hermitian and coercive. -/
def RegularAt (P Q : Form n) (s : ℝ) : Prop :=
  (∀ v u : H1Torus n, star ((P + (s : ℂ) • Q) u v) = (P + (s : ℂ) • Q) v u) ∧
    ∃ a > (0 : ℝ), ∀ u : H1Torus n, a * ‖u‖ ^ 2 ≤ ((P + (s : ℂ) • Q) u u).re

/-- The open set on which both form coefficients give a coercive Hermitian pencil. -/
def regularParameters (P Q : Form n) : Set ℝ := {s | RegularAt P Q s}

lemma hermitian_affine (P Q : Form n)
    (hP : ∀ v u : H1Torus n, star (P u v) = P v u)
    (hQ : ∀ v u : H1Torus n, star (Q u v) = Q v u)
    (s : ℝ) (v u : H1Torus n) :
    star ((P + (s : ℂ) • Q) u v) = (P + (s : ℂ) • Q) v u := by
  simp [add_apply, smul_apply, smul_eq_mul, star_add, star_mul, hP, hQ, mul_comm]

lemma isOpen_regularParameters (P Q : Form n)
    (hP : ∀ v u : H1Torus n, star (P u v) = P v u)
    (hQ : ∀ v u : H1Torus n, star (Q u v) = Q v u) :
    IsOpen (regularParameters P Q) := by
  rw [Metric.isOpen_iff]
  intro s hs
  obtain ⟨_, a, ha, hc⟩ := hs
  obtain ⟨B, hB, hbound⟩ := exists_form_bound Q
  let r := a / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro t ht
  have hnear : |t - s| < r := by simpa [Real.dist_eq] using ht
  refine ⟨hermitian_affine P Q hP hQ t, a / 2, by positivity, ?_⟩
  intro u
  have hq : ((P + (t : ℂ) • Q) u u).re =
      ((P + (s : ℂ) • Q) u u).re + (t - s) * (Q u u).re := by
    simp only [add_apply, smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have habs : |(Q u u).re| ≤ B * ‖u‖ ^ 2 := by
    calc
      |(Q u u).re| ≤ ‖Q u u‖ := Complex.abs_re_le_norm _
      _ ≤ B * ‖u‖ * ‖u‖ := hbound u u
      _ = _ := by ring
  have hprod : |(t - s) * (Q u u).re| ≤ (a / 2) * ‖u‖ ^ 2 := by
    rw [abs_mul]
    refine (mul_le_mul hnear.le habs (abs_nonneg _) hr.le).trans_eq ?_
    dsimp [r]
    field_simp
  rw [hq]
  linarith only [hc u, hprod, neg_abs_le ((t - s) * (Q u u).re)]

/-- Coercivity at both endpoints implies coercivity throughout the unit interval. -/
lemma regularAt_unitInterval (P Q : Form n) (h₀ : RegularAt P Q 0) (h₁ : RegularAt P Q 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : RegularAt P Q s := by
  obtain ⟨hH₀, a, ha, hc₀⟩ := h₀
  obtain ⟨hH₁, b, hb, hc₁⟩ := h₁
  have hMix (v u : H1Torus n) : (P + (s : ℂ) • Q) v u =
      ((1 - s : ℝ) : ℂ) * (P + ((0 : ℝ) : ℂ) • Q) v u +
        (s : ℂ) * (P + ((1 : ℝ) : ℂ) • Q) v u := by
    simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_sub, add_apply, smul_apply,
      smul_eq_mul, zero_mul, add_zero, one_mul]
    ring
  refine ⟨?_, min a b, lt_min ha hb, ?_⟩
  · intro v u
    have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [hMix, star_add, star_mul, hreal, hH₀, hH₁, mul_comm]
  · intro u
    rw [hMix]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have h₀' := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg ‖u‖)).trans (hc₀ u)) (sub_nonneg.mpr hs.2)
    have h₁' := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg ‖u‖)).trans (hc₁ u)) hs.1
    linarith only [h₀', h₁']

private def formEquiv (P Q : Form n) (s : ℝ) (h : RegularAt P Q s) :
    H1Torus n ≃L[ℂ] H1Torus n :=
  Fibre.coerciveFormEquiv _ h.1 h.2.choose_spec.1 h.2.choose_spec.2

@[simp]
private lemma formEquiv_toContinuousLinearMap (P Q : Form n) (s : ℝ) (h : RegularAt P Q s) :
    (formEquiv P Q s h).toContinuousLinearMap = Fibre.formOperator (P + (s : ℂ) • Q) := by
  rw [formEquiv, Fibre.coerciveFormEquiv_toContinuousLinearMap]

/-- The form inverse applied to the adjoint of the physical embedding. -/
def lift (P Q : Form n) (z : ℂ) : L2T n →L[ℂ] H1Torus n :=
  (Ring.inverse (Fibre.formOperator (P + z • Q))).comp h1TorusToL2.adjoint

/-- The compact resolvent on the physical `L²` space. -/
def resolvent (P Q : Form n) (z : ℂ) : L2T n →L[ℂ] L2T n :=
  h1TorusToL2.comp (lift P Q z)

lemma compact_resolvent (P Q : Form n) (z : ℂ) : IsCompactOperator (resolvent P Q z) :=
  (isCompactOperator_h1TorusToL2 (n := n)).comp_clm _

lemma analyticAt_resolvent (P Q : Form n) {s : ℝ} (h : RegularAt P Q s) :
    AnalyticAt ℂ (resolvent P Q) (s : ℂ) :=
  Fibre.analyticAt_affineFormResolvent h1TorusToL2 P Q (s : ℂ)
    (Fibre.isUnit_formOperator_of_coercive _ h.1 h.2.choose_spec.1 h.2.choose_spec.2)

lemma analyticAt_lift (P Q : Form n) {s : ℝ} (h : RegularAt P Q s) :
    AnalyticAt ℂ (lift P Q) (s : ℂ) := by
  let B₀ := Fibre.formOperator P
  let B₁ := Fibre.formOperator Q
  have hOp (z : ℂ) : Fibre.formOperator (P + z • Q) = B₀ + z • B₁ := by
    rw [Fibre.formOperator_add, Fibre.formOperator_smul]
  have hU : IsUnit (B₀ + (s : ℂ) • B₁) := by
    rw [← hOp]
    exact Fibre.isUnit_formOperator_of_coercive _ h.1 h.2.choose_spec.1 h.2.choose_spec.2
  have hAff : AnalyticAt ℂ (fun z : ℂ => B₀ + z • B₁) (s : ℂ) :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hInvAt : AnalyticAt ℂ Ring.inverse (B₀ + (s : ℂ) • B₁) := analyticAt_inverse hU.unit
  let p := (ContinuousLinearMap.compL ℂ (L2T n) (H1Torus n) (H1Torus n)).flip h1TorusToL2.adjoint
  have hp := (p.analyticAt _).comp (hInvAt.comp (f := fun z : ℂ => B₀ + z • B₁) hAff)
  change AnalyticAt ℂ (fun z : ℂ =>
    (Ring.inverse (Fibre.formOperator (P + z • Q))).comp h1TorusToL2.adjoint) (s : ℂ)
  simp_rw [hOp]
  exact hp

lemma analyticAt_real_resolvent (P Q : Form n) {s : ℝ} (h : RegularAt P Q s) :
    AnalyticAt ℝ (fun t : ℝ => resolvent P Q (t : ℂ)) s := by
  have hA : AnalyticAt ℝ (resolvent P Q) (s : ℂ) := (analyticAt_resolvent P Q h).restrictScalars
  exact hA.comp (Complex.ofRealCLM.analyticAt s)

private lemma resolvent_eq_weakResolvent (P Q : Form n) {s : ℝ} (h : RegularAt P Q s) :
    resolvent P Q (s : ℂ) = Fibre.weakResolvent h1TorusToL2 (formEquiv P Q s h) := by
  rw [Fibre.weakResolvent_eq_ringInverse, formEquiv_toContinuousLinearMap, resolvent, lift]

lemma selfAdjoint_resolvent (P Q : Form n) {s : ℝ} (h : RegularAt P Q s) :
    IsSelfAdjoint (resolvent P Q (s : ℂ)) := by
  rw [resolvent_eq_weakResolvent P Q h]
  apply Fibre.weakResolvent_isSelfAdjoint
  rw [formEquiv_toContinuousLinearMap]
  exact Fibre.formOperator_isSelfAdjoint _ h.1

/-- The weak eigenvalues of the affine form at a real parameter. -/
def weakEnergies (P Q : Form n) (s : ℝ) : Set ℝ :=
  {E | ∃ u : H1Torus n, u ≠ 0 ∧ ∀ v : H1Torus n, (P + (s : ℂ) • Q) v u =
    (E : ℂ) * inner ℂ (h1TorusToL2 v) (h1TorusToL2 u)}

lemma mem_weakEnergies_iff_resolvent (P Q : Form n) {s E : ℝ} (h : RegularAt P Q s) :
    E ∈ weakEnergies P Q s ↔
      ∃ v : L2T n, v ≠ 0 ∧ (E : ℂ) • resolvent P Q (s : ℂ) v = v := by
  let B := formEquiv P Q s h
  let J := h1TorusToL2 (n := n)
  let e := (E : ℂ)
  have hJ : Function.Injective J := h1TorusToL2_injective n
  have hEq (u : H1Torus n) :
      Fibre.IsWeakEigenpair J B.toContinuousLinearMap u e ↔
        u ≠ 0 ∧ ∀ v : H1Torus n, (P + (s : ℂ) • Q) v u = e * inner ℂ (J v) (J u) := by
    rw [show B.toContinuousLinearMap = Fibre.formOperator (P + (s : ℂ) • Q)
      by simp [B], Fibre.isWeakEigenpair_formOperator_iff]
  rw [resolvent_eq_weakResolvent P Q h]
  change (∃ u, u ≠ 0 ∧ ∀ v, (P + (s : ℂ) • Q) v u = e * inner ℂ (J v) (J u)) ↔
    ∃ v, v ≠ 0 ∧ e • Fibre.weakResolvent J B v = v
  simp_rw [← hEq]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨J u, fun hz => hu (hJ (by simpa [J] using hz)), ?_⟩
    change B u = e • J.adjoint (J u) at he
    have he' := congrArg B.symm he
    change B.symm (B u) = _ at he'
    rw [ContinuousLinearEquiv.symm_apply_apply, map_smul] at he'
    simpa only [Fibre.weakResolvent_apply, map_smul] using congrArg J he'.symm
  · rintro ⟨v, hv, he⟩
    let u := e • B.symm (J.adjoint v)
    have hJu : J u = v := by simpa only [u, Fibre.weakResolvent_apply, map_smul] using he
    refine ⟨u, fun hz => hv (by simpa [hz] using hJu.symm), ?_⟩
    change B u = e • J.adjoint (J u)
    rw [hJu]
    simp only [u, map_smul, ContinuousLinearEquiv.apply_symm_apply]

lemma isClosed_weakEnergyGraph (P Q : Form n) (I : Set ℝ)
    (h : ∀ s ∈ I, RegularAt P Q s) :
    IsClosed {p : I × ℝ | p.2 ∈ weakEnergies P Q p.1.val} := by
  let R : I → L2T n →L[ℂ] L2T n := fun s => resolvent P Q (s.val : ℂ)
  have hR : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro s
    exact ContinuousAt.comp' (f := (Subtype.val : I → ℝ))
      (analyticAt_real_resolvent P Q (h s.val s.property)).continuousAt continuous_subtype_val.continuousAt
  have hGraph := Fibre.isClosed_resolventEnergyGraph R hR
    (fun s => compact_resolvent P Q (s.val : ℂ)) 0
  convert hGraph using 1
  ext p
  simpa only [Set.mem_ofPred_eq, add_zero, R] using
    mem_weakEnergies_iff_resolvent P Q (E := p.2) (h p.1.val p.1.property)

private lemma normalized_lift_of_resolvent (P Q : Form n) {s μ : ℝ} (h : RegularAt P Q s)
    (hμ : μ ≠ 0) (v : L2T n) (hv : ‖v‖ = 1)
    (hEigen : resolvent P Q (s : ℂ) v = (μ : ℂ) • v) :
    NormalizedWeakVector P Q s μ⁻¹ (((μ⁻¹ : ℝ) : ℂ) • lift P Q (s : ℂ) v) := by
  let u := ((μ⁻¹ : ℝ) : ℂ) • lift P Q (s : ℂ) v
  let J := h1TorusToL2 (n := n)
  let B := formEquiv P Q s h
  have hJu : J u = v := by
    change J (((μ⁻¹ : ℝ) : ℂ) • lift P Q (s : ℂ) v) = v
    rw [map_smul]
    change ((μ⁻¹ : ℝ) : ℂ) • resolvent P Q (s : ℂ) v = v
    rw [hEigen, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ, Complex.ofReal_one, one_smul]
  have hB : B.toContinuousLinearMap = Fibre.formOperator (P + (s : ℂ) • Q) := by simp [B]
  have hInv : Ring.inverse B.toContinuousLinearMap = B.symm.toContinuousLinearMap :=
    Ring.inverse_unit B.toUnit
  refine ⟨by change ‖J u‖ = 1; rw [hJu, hv], ?_⟩
  have hWeak : Fibre.IsWeakEigenpair J (Fibre.formOperator (P + (s : ℂ) • Q))
      u ((μ⁻¹ : ℝ) : ℂ) := by
    rw [← hB]
    refine ⟨fun hu => ?_, ?_⟩
    · have hzero : v = 0 := by simpa [hu] using hJu.symm
      simp [hzero] at hv
    · change B u = ((μ⁻¹ : ℝ) : ℂ) • J.adjoint (J u)
      rw [hJu]
      change B (((μ⁻¹ : ℝ) : ℂ) • (Ring.inverse (Fibre.formOperator (P + (s : ℂ) • Q)))
        (J.adjoint v)) = _
      rw [← hB, hInv, map_smul]
      exact congrArg (((μ⁻¹ : ℝ) : ℂ) • ·) (B.apply_symm_apply (J.adjoint v))
  intro w
  simpa only [add_apply, smul_apply, smul_eq_mul] using
    ((Fibre.isWeakEigenpair_formOperator_iff J _ u _).1 hWeak).2 w

/-- An analytic unit resolvent eigenvector germ yields a normalized weak
eigenvector germ, with reciprocal eigenvalue. -/
theorem exists_analyticWeak_lift_of_resolvent (P Q : Form n)
    {t : ℝ} (h : ∀ᶠ s : ℝ in 𝓝 t, RegularAt P Q s)
    {μ : ℝ → ℝ} {v : ℝ → L2T n} (hμ : AnalyticAt ℝ μ t) (hμ₀ : μ t ≠ 0)
    (hv : AnalyticAt ℝ v t)
    (hEigen : ∀ᶠ s : ℝ in 𝓝 t, resolvent P Q (s : ℂ) (v s) = (μ s : ℂ) • v s)
    (hNorm : ∀ᶠ s : ℝ in 𝓝 t, ‖v s‖ = 1) :
    ∃ u : ℝ → H1Torus n, AnalyticAt ℝ u t ∧ AnalyticAt ℝ (fun s => (μ s)⁻¹) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, NormalizedWeakVector P Q s (μ s)⁻¹ (u s) := by
  have hA : AnalyticAt ℝ (lift P Q) (t : ℂ) :=
    (analyticAt_lift P Q h.self_of_nhds).restrictScalars
  have hA' : AnalyticAt ℝ (fun s : ℝ => lift P Q (s : ℂ)) t :=
    hA.comp (Complex.ofRealCLM.analyticAt t)
  let ev : L2T n →L[ℝ] (L2T n →L[ℂ] H1Torus n) →L[ℝ] H1Torus n :=
    (ContinuousLinearMap.apply ℂ (H1Torus n)).bilinearRestrictScalars ℝ
  have hv' : AnalyticAt ℝ (fun s : ℝ => lift P Q (s : ℂ) (v s)) t :=
    (ev.analyticAt_bilinear (v t, lift P Q (t : ℂ))).comp₂ hv hA'
  let u (s : ℝ) := ((μ s)⁻¹ : ℝ) • lift P Q (s : ℂ) (v s)
  have hu : AnalyticAt ℝ u t := (hμ.inv hμ₀).smul hv'
  refine ⟨u, hu, hμ.inv hμ₀, ?_⟩
  filter_upwards [h, hEigen, hNorm, hμ.continuousAt.eventually_ne hμ₀] with s hs hE hN hμs
  have heq : u s = (((μ s)⁻¹ : ℝ) : ℂ) • lift P Q (s : ℂ) (v s) := by
    simpa [u] using (smul_assoc ((μ s)⁻¹) (1 : ℂ) (lift P Q (s : ℂ) (v s))).symm
  rw [heq]
  exact normalized_lift_of_resolvent P Q hs hμs (v s) hN hE

private lemma real_smul_l2 (r : ℝ) (v : L2T n) : r • v = (r : ℂ) • v := by
  simpa using (smul_assoc r (1 : ℂ) v).symm

lemma resolvent_eigenvalue_of_mem_weakEnergies (P Q : Form n) {s E : ℝ}
    (hs : RegularAt P Q s) (hE : E ∈ weakEnergies P Q s) :
    E ≠ 0 ∧ ∃ v : L2T n, v ≠ 0 ∧ resolvent P Q (s : ℂ) v = E⁻¹ • v := by
  obtain ⟨v, hv, he⟩ := (mem_weakEnergies_iff_resolvent P Q hs).1 hE
  rw [← real_smul_l2] at he
  have hE₀ : E ≠ 0 := fun h₀ => hv (by simpa [h₀] using he.symm)
  refine ⟨hE₀, v, hv, ?_⟩
  calc
    resolvent P Q (s : ℂ) v = E⁻¹ • (E • resolvent P Q (s : ℂ) v) := by
      rw [smul_smul, inv_mul_cancel₀ hE₀, one_smul]
    _ = E⁻¹ • v := by rw [he]

lemma mem_weakEnergies_of_normalizedWeakVector (P Q : Form n) {s E : ℝ} {u : H1Torus n}
    (h : NormalizedWeakVector P Q s E u) : E ∈ weakEnergies P Q s := by
  obtain ⟨hn, hEq⟩ := h
  refine ⟨u, fun h₀ => by simp [h₀] at hn, ?_⟩
  intro v
  simpa only [add_apply, smul_apply, smul_eq_mul] using hEq v

/-- Local analytic resolvent clusters give local analytic weak clusters for
any regular affine form family on an open real parameter set. -/
theorem hasLocalAnalyticWeakClusters_of_resolventClusters (P Q : Form n) (I : Set ℝ)
    (hI : IsOpen I) (hRegular : ∀ s ∈ I, RegularAt P Q s)
    (h : HasLocalResolventClusters (fun s : ℝ => resolvent P Q (s : ℂ)) I) :
    HasLocalAnalyticWeakClusters P Q (weakEnergies P Q) I := by
  classical
  intro s hs E hE
  obtain ⟨hE₀, hEigen⟩ := resolvent_eigenvalue_of_mem_weakEnergies P Q (hRegular s hs) hE
  obtain ⟨δ, fs, hδ, hbranches, hcover⟩ := h s hs E⁻¹ (inv_ne_zero hE₀) hEigen
  let fs' := fs.toFinset
  let invBranch (f : ℝ → ℝ) (t : ℝ) := (f t)⁻¹
  have hIn : ∀ᶠ t : ℝ in 𝓝 s, t ∈ I := hI.mem_nhds hs
  have hreg : ∀ᶠ t : ℝ in 𝓝 s, RegularAt P Q t :=
    hIn.mono fun t ht => hRegular t ht
  have hLift (f : fs') : ∃ u : ℝ → H1Torus n, ∀ᶠ t : ℝ in 𝓝 s,
      AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ u t ∧
      NormalizedWeakVector P Q t (invBranch f t) (u t) := by
    obtain ⟨hf₀, hf, v, hv, hV⟩ := hbranches f (List.mem_toFinset.mp f.property)
    have hV' : ∀ᶠ t : ℝ in 𝓝 s, resolvent P Q (t : ℂ) (v t) = (f.val t : ℂ) • v t :=
      hV.mono fun t ht => ht.2.trans (real_smul_l2 (f.val t) (v t))
    obtain ⟨u, hu, hfn, hNorm⟩ := exists_analyticWeak_lift_of_resolvent P Q hreg
      hf hf₀ hv hV' (hV.mono fun _ ht => ht.1)
    refine ⟨u, ?_⟩
    filter_upwards [hfn.eventually_analyticAt, hu.eventually_analyticAt, hNorm] with t hft hut hNt
    exact ⟨hft, hut, hNt⟩
  choose u hu using hLift
  have hAll := Filter.eventually_all.2 hu
  have hEvents : {t : ℝ | t ∈ I ∧
      (∀ f : fs', AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ (u f) t ∧
        NormalizedWeakVector P Q t (invBranch f t) (u f t)) ∧
      ∀ e : ℝ, |e - E⁻¹| < δ → (∃ v : L2T n, v ≠ 0 ∧ resolvent P Q (t : ℂ) v = e • v) →
        ∃ f ∈ fs, e = f t} ∈ 𝓝 s := by
    filter_upwards [hI.mem_nhds hs, hAll, hcover] with t ht hUt hCt
    exact ⟨ht, hUt, hCt⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hEvents
  have hLocal (t : ℝ) (ht : t ∈ Ioo (s - r) (s + r)) :
      t ∈ I ∧
      (∀ f : fs', AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ (u f) t ∧
        NormalizedWeakVector P Q t (invBranch f t) (u f t)) ∧
      ∀ e : ℝ, |e - E⁻¹| < δ → (∃ v : L2T n, v ≠ 0 ∧ resolvent P Q (t : ℂ) v = e • v) →
        ∃ f ∈ fs, e = f t := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnear : {e : ℝ | |e⁻¹ - E⁻¹| < δ} ∈ 𝓝 E := by
    change ∀ᶠ e : ℝ in 𝓝 E, |e⁻¹ - E⁻¹| < δ
    simpa only [Metric.mem_ball, Real.dist_eq] using
      (continuousAt_inv₀ hE₀).tendsto.eventually (Metric.ball_mem_nhds E⁻¹ hδ)
  obtain ⟨ε, hε, hnearBall⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r, ε, fs'.image invBranch, hr, hε, fun t ht => (hLocal t ht).1, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    let b : fs' := ⟨g, hg⟩
    have hb (t : ℝ) (ht : t ∈ Ioo (s - r) (s + r)) := (hLocal t ht).2.1 b
    exact ⟨⟨fun t ht => (hb t ht).1,
      fun t ht => mem_weakEnergies_of_normalizedWeakVector P Q (hb t ht).2.2⟩,
      u b, fun t ht => (hb t ht).2.1, fun t ht => (hb t ht).2.2⟩
  · intro t ht e he heNear
    have hi : |e⁻¹ - E⁻¹| < δ := hnearBall (by simpa only [Metric.mem_ball, Real.dist_eq] using heNear)
    have hev := (resolvent_eigenvalue_of_mem_weakEnergies P Q (hRegular t (hLocal t ht).1) he).2
    obtain ⟨g, hg, heq⟩ := (hLocal t ht).2.2 e⁻¹ hi hev
    refine ⟨invBranch g, Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, rfl⟩, ?_⟩
    change e = (g t)⁻¹
    rw [← heq, inv_inv]

end FlatBands.AffineFibre
