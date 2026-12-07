import FlatBands.TorusTheorem
import FlatBands.TorusRellichBridge

/-!
# Local analytic clusters of weak Bloch eigenvalues

Finite analytic clusters of nonzero eigenvalues of the compact resolvent lift
through the inverse form operator. Taking reciprocals gives weak eigenvalues.
-/

noncomputable section

open Set Filter
open scoped Topology InnerProductSpace

namespace FlatBands

/-- A finite local real-analytic family of normalized resolvent eigenpairs near
a nonzero eigenvalue. The family covers all real eigenvalues in a neighborhood
of the specified eigenvalue, for all parameters sufficiently close to the
base point. -/
def HasLocalResolventClusters {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : ℝ → H →L[ℂ] H) (I : Set ℝ) : Prop :=
  ∀ s ∈ I, ∀ μ : ℝ, μ ≠ 0 → (∃ v : H, v ≠ 0 ∧ R s v = μ • v) →
    ∃ (δ : ℝ) (fs : List (ℝ → ℝ)), 0 < δ ∧
      (∀ f ∈ fs, f s ≠ 0 ∧ AnalyticAt ℝ f s ∧ ∃ v : ℝ → H, AnalyticAt ℝ v s ∧
        ∀ᶠ t : ℝ in 𝓝 s, ‖v t‖ = 1 ∧ R t (v t) = f t • v t) ∧
      ∀ᶠ t : ℝ in 𝓝 s, ∀ e : ℝ, |e - μ| < δ → (∃ v : H, v ≠ 0 ∧ R t v = e • v) →
        ∃ f ∈ fs, e = f t

namespace TorusFibre

open FourierTorus

variable {n : ℕ}

private lemma real_smul_l2 (r : ℝ) (v : L2T n) : r • v = (r : ℂ) • v := by
  simpa using (smul_assoc r (1 : ℂ) v).symm

/-- A weak energy of the shifted form is nonzero and gives a reciprocal
eigenvalue of the compact resolvent. -/
lemma resolvent_eigenvalue_of_mem_shiftedWeakEnergies (D : Coefficients n) (k : Fin n → ℝ)
    (j : Fin n) {s E : ℝ} (hs : s ∈ admissible D j) (hE : E ∈ shiftedWeakEnergies D k j s) :
    E ≠ 0 ∧ ∃ v : L2T n, v ≠ 0 ∧
      fibreResolvent D k j (commonMassShift D) s v = E⁻¹ • v := by
  have h := (mem_weakEnergies_iff_resolvent D k j s (E - commonMassShift D) hs).1 hE
  obtain ⟨v, hv, he⟩ := h
  rw [sub_add_cancel, ← real_smul_l2] at he
  have hE₀ : E ≠ 0 := fun h₀ => hv (by simpa [h₀] using he.symm)
  refine ⟨hE₀, v, hv, ?_⟩
  calc
    fibreResolvent D k j (commonMassShift D) s v =
        E⁻¹ • (E • fibreResolvent D k j (commonMassShift D) s v) := by
      rw [smul_smul, inv_mul_cancel₀ hE₀, one_smul]
    _ = E⁻¹ • v := by rw [he]

private lemma mem_shiftedWeakEnergies_of_normalizedWeakVector
    (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) {s E : ℝ} {u : H1Torus n}
    (h : NormalizedWeakVector (blochForm D k + (commonMassShift D : ℂ) • massForm)
      (axialForm k j) s E u) : E ∈ shiftedWeakEnergies D k j s := by
  obtain ⟨hn, hEq⟩ := h
  change E - commonMassShift D ∈ weakEnergies D k j s
  apply (mem_weakEnergies_iff_shifted D k j (commonMassShift D) s (E - commonMassShift D)).2
  refine ⟨u, fun h₀ => by simp [h₀] at hn, ?_⟩
  intro v
  simpa only [shiftedBlochForm_eq_affine, add_apply, smul_apply, smul_eq_mul,
    sub_add_cancel] using hEq v

/-- The local resolvent cluster gives the normalized analytic weak clusters
needed in the continuation and comparison proof. -/
theorem hasAnalyticWeakClusters_of_resolventClusters (D : Coefficients n) (k : Fin n → ℝ)
    (j : Fin n) (h : HasLocalResolventClusters
      (fun s : ℝ => fibreResolvent D k j (commonMassShift D) s) (admissible D j)) :
    HasAnalyticWeakClusters D k j := by
  classical
  let P := blochForm D k + (commonMassShift D : ℂ) • massForm
  let Q := axialForm k j
  let I := admissible D j
  let energy := shiftedWeakEnergies D k j
  change HasLocalAnalyticWeakClusters P Q energy I
  intro s hs E hE
  obtain ⟨hE₀, hEigen⟩ := resolvent_eigenvalue_of_mem_shiftedWeakEnergies D k j hs hE
  obtain ⟨δ, fs, hδ, hbranches, hcover⟩ := h s hs E⁻¹ (inv_ne_zero hE₀) hEigen
  let fs' := fs.toFinset
  let invBranch (f : ℝ → ℝ) (t : ℝ) := (f t)⁻¹
  have hLift (f : fs') : ∃ u : ℝ → H1Torus n,
      ∀ᶠ t : ℝ in 𝓝 s,
        AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ u t ∧
        NormalizedWeakVector P Q t (invBranch f t) (u t) := by
    have hmem : (f : ℝ → ℝ) ∈ fs := List.mem_toFinset.mp f.property
    obtain ⟨hf₀, hf, v, hv, hV⟩ := hbranches f hmem
    have hV' : ∀ᶠ t : ℝ in 𝓝 s,
        fibreResolvent D k j (commonMassShift D) t (v t) = (f.val t : ℂ) • v t :=
      hV.mono fun t ht => ht.2.trans (real_smul_l2 (f.val t) (v t))
    obtain ⟨u, hu, hfn, hNorm⟩ := exists_analyticWeak_lift_of_resolvent D k j hs
      hf hf₀ hv hV' (hV.mono fun _ ht => ht.1)
    refine ⟨u, ?_⟩
    filter_upwards [hfn.eventually_analyticAt, hu.eventually_analyticAt, hNorm] with t hft hut hNt
    exact ⟨hft, hut, hNt.1, fun w => by
      simpa only [P, Q, invBranch, shiftedBlochForm_eq_affine, add_apply, smul_apply,
        smul_eq_mul] using hNt.2 w⟩
  choose u hu using hLift
  have hAll := Filter.eventually_all.2 hu
  have hEvents : {t : ℝ | t ∈ I ∧
      (∀ f : fs', AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ (u f) t ∧
        NormalizedWeakVector P Q t (invBranch f t) (u f t)) ∧
      ∀ e : ℝ, |e - E⁻¹| < δ →
        (∃ v : L2T n, v ≠ 0 ∧ fibreResolvent D k j (commonMassShift D) t v = e • v) →
        ∃ f ∈ fs, e = f t} ∈ 𝓝 s := by
    filter_upwards [(admissible_isOpen D j).mem_nhds hs, hAll, hcover] with t ht hUt hCt
    exact ⟨ht, hUt, hCt⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hEvents
  have hLocal (t : ℝ) (ht : t ∈ Ioo (s - r) (s + r)) :
      t ∈ I ∧
      (∀ f : fs', AnalyticAt ℝ (invBranch f) t ∧ AnalyticAt ℝ (u f) t ∧
        NormalizedWeakVector P Q t (invBranch f t) (u f t)) ∧
      ∀ e : ℝ, |e - E⁻¹| < δ →
        (∃ v : L2T n, v ≠ 0 ∧ fibreResolvent D k j (commonMassShift D) t v = e • v) →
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
      fun t ht => mem_shiftedWeakEnergies_of_normalizedWeakVector D k j (hb t ht).2.2⟩,
      u b, fun t ht => (hb t ht).2.1, fun t ht => (hb t ht).2.2⟩
  · intro t ht e he heNear
    have hi : |e⁻¹ - E⁻¹| < δ := hnearBall (by simpa only [Metric.mem_ball, Real.dist_eq] using heNear)
    have hev := (resolvent_eigenvalue_of_mem_shiftedWeakEnergies D k j (hLocal t ht).1 he).2
    obtain ⟨g, hg, heq⟩ := (hLocal t ht).2.2 e⁻¹ hi hev
    refine ⟨invBranch g, Finset.mem_image.mpr ⟨g, List.mem_toFinset.mpr hg, rfl⟩, ?_⟩
    change e = (g t)⁻¹
    rw [← heq, inv_inv]

end TorusFibre
end FlatBands
