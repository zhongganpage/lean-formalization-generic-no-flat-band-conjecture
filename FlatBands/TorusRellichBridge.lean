import FlatBands.TorusEnergy

/-!
# Lifting analytic resolvent eigenvectors to the weak Bloch form
-/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace FlatBands.TorusFibre

open FourierTorus

variable {n : ℕ}

/-- Before composing with the Sobolev embedding, the shifted form inverse
maps data in physical `L²` to the periodic form domain. -/
def liftResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (M : ℝ) (z : ℂ) :
    L2T n →L[ℂ] H1Torus n :=
  (Ring.inverse (Fibre.formOperator (shiftedBlochForm D k j₀ M z))).comp h1TorusToL2.adjoint

lemma analyticAt_liftResolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a : ℝ) (ha : 0 < a)
    (hc : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re) :
    AnalyticAt ℂ (liftResolvent D k j₀ M) (s : ℂ) := by
  let B₀ := Fibre.formOperator (blochForm D k + (M : ℂ) • massForm)
  let B₁ := Fibre.formOperator (axialForm k j₀)
  have hOp (z : ℂ) : Fibre.formOperator (shiftedBlochForm D k j₀ M z) = B₀ + z • B₁ := by
    rw [shiftedBlochForm_eq_affine, Fibre.formOperator_add, Fibre.formOperator_smul]
  have hU : IsUnit (B₀ + (s : ℂ) • B₁) := by
    rw [← hOp]
    exact Fibre.isUnit_formOperator_of_coercive _ (shiftedBlochForm_hermitian D k j₀ M s) ha hc
  have hAff : AnalyticAt ℂ (fun z : ℂ => B₀ + z • B₁) (s : ℂ) :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hInvAt : AnalyticAt ℂ Ring.inverse (B₀ + (s : ℂ) • B₁) := analyticAt_inverse hU.unit
  have hInv := hInvAt.comp (f := fun z : ℂ => B₀ + z • B₁) hAff
  let J := h1TorusToL2 (n := n)
  let pre := (ContinuousLinearMap.compL ℂ (L2T n) (H1Torus n) (H1Torus n)).flip J.adjoint
  have h := (pre.analyticAt _).comp hInv
  change AnalyticAt ℂ (fun z : ℂ =>
    (Ring.inverse (Fibre.formOperator (shiftedBlochForm D k j₀ M z))).comp J.adjoint) (s : ℂ)
  simp_rw [hOp]
  exact h

/-- A nonzero compact-resolvent eigenvalue determines a weak eigenvector. -/
def liftResolventEigenvector (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n) (M s μ : ℝ)
    (v : L2T n) : H1Torus n :=
  ((μ⁻¹ : ℝ) : ℂ) • liftResolvent D k j₀ M s v

lemma liftResolventEigenvector_spec (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M s a μ : ℝ) (ha : 0 < a)
    (hc : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (s : ℂ) u u).re)
    (v : L2T n) (hμ : μ ≠ 0) (hv : ‖v‖ = 1)
    (he : fibreResolvent D k j₀ M s v = (μ : ℂ) • v) :
    ‖h1TorusToL2 (liftResolventEigenvector D k j₀ M s μ v)‖ = 1 ∧
      ∀ w : H1Torus n,
        shiftedBlochForm D k j₀ M s w (liftResolventEigenvector D k j₀ M s μ v) =
          ((μ⁻¹ : ℝ) : ℂ) *
            inner ℂ (h1TorusToL2 w) (h1TorusToL2 (liftResolventEigenvector D k j₀ M s μ v)) := by
  let u := liftResolventEigenvector D k j₀ M s μ v
  let J := h1TorusToL2 (n := n)
  let B := fibreFormEquiv D k j₀ M s a ha hc
  have hJu : J u = v := by
    change J (((μ⁻¹ : ℝ) : ℂ) • liftResolvent D k j₀ M s v) = v
    rw [map_smul]
    change ((μ⁻¹ : ℝ) : ℂ) • fibreResolvent D k j₀ M s v = v
    rw [he, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ, Complex.ofReal_one, one_smul]
  have hB : B.toContinuousLinearMap = Fibre.formOperator (shiftedBlochForm D k j₀ M (s : ℂ)) := by
    simp [B, fibreFormEquiv]
  have hInv : Ring.inverse B.toContinuousLinearMap = B.symm.toContinuousLinearMap :=
    Ring.inverse_unit B.toUnit
  refine ⟨by change ‖J u‖ = 1; rw [hJu, hv], ?_⟩
  have hWeak : Fibre.IsWeakEigenpair J (Fibre.formOperator (shiftedBlochForm D k j₀ M (s : ℂ)))
      u ((μ⁻¹ : ℝ) : ℂ) := by
    rw [← hB]
    refine ⟨fun h => ?_, ?_⟩
    · have hzero : v = 0 := by simpa [h] using hJu.symm
      simp [hzero] at hv
    · change B u = ((μ⁻¹ : ℝ) : ℂ) • J.adjoint (J u)
      rw [hJu]
      change B (((μ⁻¹ : ℝ) : ℂ) •
        (Ring.inverse (Fibre.formOperator (shiftedBlochForm D k j₀ M (s : ℂ)))) (J.adjoint v)) = _
      rw [← hB, hInv, map_smul]
      exact congrArg (((μ⁻¹ : ℝ) : ℂ) • ·) (B.apply_symm_apply (J.adjoint v))
  exact ((Fibre.isWeakEigenpair_formOperator_iff J _ u _).1 hWeak).2

lemma analyticAt_liftResolventEigenvector (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    (M t a : ℝ) (ha : 0 < a)
    (hc : ∀ u, a * ‖u‖ ^ 2 ≤ (shiftedBlochForm D k j₀ M (t : ℂ) u u).re)
    {μ : ℝ → ℝ} {v : ℝ → L2T n} (hμ : AnalyticAt ℝ μ t) (hμ₀ : μ t ≠ 0)
    (hv : AnalyticAt ℝ v t) :
    AnalyticAt ℝ (fun s => liftResolventEigenvector D k j₀ M s (μ s) (v s)) t := by
  have hA : AnalyticAt ℝ (liftResolvent D k j₀ M) (t : ℂ) :=
    (analyticAt_liftResolvent D k j₀ M t a ha hc).restrictScalars
  have hA' : AnalyticAt ℝ (fun s : ℝ => liftResolvent D k j₀ M (s : ℂ)) t :=
    hA.comp (Complex.ofRealCLM.analyticAt t)
  let ev : L2T n →L[ℝ] (L2T n →L[ℂ] H1Torus n) →L[ℝ] H1Torus n :=
    (ContinuousLinearMap.apply ℂ (H1Torus n)).bilinearRestrictScalars ℝ
  have hv' : AnalyticAt ℝ (fun s : ℝ => liftResolvent D k j₀ M (s : ℂ) (v s)) t :=
    (ev.analyticAt_bilinear (v t, liftResolvent D k j₀ M (t : ℂ))).comp₂ hv hA'
  have h := (hμ.inv hμ₀).smul hv'
  convert h using 1
  funext s
  change (((μ s)⁻¹ : ℝ) : ℂ) • liftResolvent D k j₀ M s (v s) =
    (μ s)⁻¹ • liftResolvent D k j₀ M s (v s)
  simpa using smul_assoc ((μ s)⁻¹) (1 : ℂ) (liftResolvent D k j₀ M s (v s))

/-- A real-analytic normalized resolvent eigenpair with nonzero eigenvalue
gives a real-analytic normalized weak eigenpair for the shifted form. -/
theorem exists_analyticWeak_lift_of_resolvent (D : Coefficients n) (k : Fin n → ℝ) (j₀ : Fin n)
    {t : ℝ} (ht : t ∈ admissible D j₀) {μ : ℝ → ℝ} {v : ℝ → L2T n}
    (hμ : AnalyticAt ℝ μ t) (hμ₀ : μ t ≠ 0) (hv : AnalyticAt ℝ v t)
    (hEigen : ∀ᶠ s : ℝ in 𝓝 t,
      fibreResolvent D k j₀ (commonMassShift D) s (v s) = (μ s : ℂ) • v s)
    (hNorm : ∀ᶠ s : ℝ in 𝓝 t, ‖v s‖ = 1) :
    ∃ u : ℝ → H1Torus n, AnalyticAt ℝ u t ∧ AnalyticAt ℝ (fun s => (μ s)⁻¹) t ∧
      ∀ᶠ s : ℝ in 𝓝 t, ‖h1TorusToL2 (u s)‖ = 1 ∧ ∀ w : H1Torus n,
        shiftedBlochForm D k j₀ (commonMassShift D) s w (u s) =
          (((μ s)⁻¹ : ℝ) : ℂ) * inner ℂ (h1TorusToL2 w) (h1TorusToL2 (u s)) := by
  obtain ⟨a, ha, hc⟩ := exists_coercive_commonMassShift D k j₀ ht
  refine ⟨fun s => liftResolventEigenvector D k j₀ (commonMassShift D) s (μ s) (v s),
    analyticAt_liftResolventEigenvector D k j₀ (commonMassShift D) t a ha hc hμ hμ₀ hv,
    hμ.inv hμ₀, ?_⟩
  filter_upwards [hEigen, hNorm, hμ.continuousAt.eventually_ne hμ₀,
    (admissible_isOpen D j₀).mem_nhds ht] with s hsEigen hsNorm hsμ hs
  obtain ⟨b, hb, hcb⟩ := exists_coercive_commonMassShift D k j₀ hs
  exact liftResolventEigenvector_spec D k j₀ (commonMassShift D) s b (μ s) hb hcb
    (v s) hsμ hsNorm hsEigen

end FlatBands.TorusFibre
