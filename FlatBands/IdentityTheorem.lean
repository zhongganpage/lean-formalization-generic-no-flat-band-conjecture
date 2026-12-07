import FlatBands.AffineFibre
import FlatBands.IdentityAdmissible
import FlatBands.IdentityContinuation
import FlatBands.TorusFormalization

open Filter Set TopologicalSpace
open scoped Topology InnerProductSpace

noncomputable section

namespace FlatBands.TorusFibre
open FourierTorus

variable {n : ℕ}

/-- Unshifted energies of the physical identity perturbation. -/
def identityWeakEnergies (D : Coefficients n) (k : Fin n → ℝ) (s : ℝ) : Set ℝ :=
  weakEnergiesOfForm (identityBlochForm D k (s : ℂ))

private theorem form_add_right_comm (P Q R : Form n) : P + Q + R = P + R + Q := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  change P v u + Q v u + R v u = P v u + R v u + Q v u
  exact add_right_comm (P v u) (Q v u) (R v u)

private theorem mem_weakEnergies_add_mass {P : Form n} {E M : ℝ} :
    E + M ∈ weakEnergiesOfForm (P + (M : ℂ) • massForm) ↔ E ∈ weakEnergiesOfForm P := by
  simp only [weakEnergiesOfForm, Set.mem_ofPred_eq, add_apply, smul_apply, smul_eq_mul,
    massForm, sesqFromInner_apply, Complex.ofReal_add, add_mul, add_right_cancel_iff]

private theorem mem_identityWeakEnergies_shifted (D : Coefficients n) (k : Fin n → ℝ)
    {s E : ℝ} :
    E + commonMassShift D ∈ AffineFibre.weakEnergies (identityBase D k) (freeFibreForm k) s ↔
      E ∈ identityWeakEnergies D k s := by
  change _ ∈ weakEnergiesOfForm (identityBase D k + (s : ℂ) • freeFibreForm k) ↔ _
  rw [identityBase, form_add_right_comm, ← identityBlochForm_eq_affine]
  exact mem_weakEnergies_add_mass

private theorem identity_regularAt (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) {s : ℝ}
    (hs : s ∈ identityAdmissible D) : AffineFibre.RegularAt (identityBase D k) (freeFibreForm k) s :=
  ⟨affineForm_hermitian s (identityBase_hermitian D k) (freeFibreForm_hermitian k),
    identityBase_coercive D k j hs⟩

private theorem hasLocalAnalyticWeakClusters_identity (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) :
    HasLocalAnalyticWeakClusters (identityBase D k) (freeFibreForm k)
      (AffineFibre.weakEnergies (identityBase D k) (freeFibreForm k)) (identityAdmissible D) := by
  let _ := separableSpace_L2T n
  let P := identityBase D k
  let Q := freeFibreForm k
  let I := identityAdmissible D
  have hI : IsOpen I := identityAdmissible_isOpen D
  have hreg (s : ℝ) (hs : s ∈ I) : AffineFibre.RegularAt P Q s := identity_regularAt D k j hs
  apply AffineFibre.hasLocalAnalyticWeakClusters_of_resolventClusters P Q I hI hreg
  exact hasLocalResolventClusters_of_finiteRellich (fun _ _ _ _ _ _ _ => finiteDimensional_rellichGerm)
    hI (fun s hs => AffineFibre.analyticAt_real_resolvent P Q (hreg s hs))
    (fun s _ => AffineFibre.compact_resolvent P Q (s : ℂ))
    (fun s hs => AffineFibre.selfAdjoint_resolvent P Q (hreg s hs))

/-- Continue an identity-shift branch to the free spectrum at the endpoint of
the reciprocal-parameter pencil. -/
theorem identity_continue_to_free (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ identityAdmissible D) {f : ℝ → ℝ}
    (hf : IsAnalyticBranchOn (AffineFibre.weakEnergies (identityBase D k) (freeFibreForm k))
      (Ioo a b) f) :
    ∃ F, IsAnalyticBranchOn (AffineFibre.weakEnergies (identityBase D k) (freeFibreForm k))
        (Ioi a) F ∧ EqOn F f (Ioo a b) ∧
      ∃ l ∈ weakEnergiesOfForm (freeFibreForm k), Tendsto (fun s => F s / s) atTop (𝓝 l) := by
  let P := identityBase D k
  let Q := freeFibreForm k
  let I := identityAdmissible D
  let W := AffineFibre.weakEnergies P Q
  let M := freeMassShift k
  let Q' := Q + (M : ℂ) • massForm
  let J := AffineFibre.regularParameters Q' P
  let endpoint (r : ℝ) := {E : ℝ | E + M ∈ AffineFibre.weakEnergies Q' P r}
  have hI : IsOpen I := identityAdmissible_isOpen D
  have hP := identityBase_hermitian D k
  have hQ := freeFibreForm_hermitian k
  have hQ' (v u : H1Torus n) : Q' v u = star (Q' u v) :=
    (affineForm_hermitian M hQ massForm_hermitian v u).symm
  have hJ : IsOpen J := AffineFibre.isOpen_regularParameters Q' P
    (fun v u => (hQ' v u).symm) (fun v u => (hP v u).symm)
  have hzero : (0 : ℝ) ∈ J := by
    refine ⟨affineForm_hermitian 0 hQ' hP, 1 / 2, by norm_num, ?_⟩
    simpa [Q', Q, M] using shiftedFreeFibre_coercive k
  have hgraph : IsClosed {p : I × ℝ | p.2 ∈ W p.1.val} :=
    AffineFibre.isClosed_weakEnergyGraph P Q I (fun _ hs => identity_regularAt D k j hs)
  have hEndpoint : IsClosed {p : J × ℝ | p.2 ∈ endpoint p.1.val} :=
    (AffineFibre.isClosed_weakEnergyGraph Q' P J (fun _ hr => hr)).preimage
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have hpos (s : ℝ) (hs : s ∈ I) (u : H1Torus n) : 0 ≤ (P u u + (s : ℂ) * Q u u).re := by
    obtain ⟨c, hc, hco⟩ := identityBase_coercive D k j hs
    simpa only [add_apply, smul_apply, smul_eq_mul] using (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hco u)
  have hscale : ∀ᶠ s : ℝ in atTop, ∀ E ∈ W s, (E / s) * (fun _ : ℝ => (1 : ℝ)) s ∈ endpoint s⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs E hE
    obtain ⟨u, hu, he⟩ := hE
    simp only [mul_one]
    change _ ∈ weakEnergiesOfForm (Q' + ((s⁻¹ : ℝ) : ℂ) • P)
    rw [show Q' + ((s⁻¹ : ℝ) : ℂ) • P =
      (Q + ((s⁻¹ : ℝ) : ℂ) • P) + (M : ℂ) • massForm by exact form_add_right_comm ..,
      mem_weakEnergies_add_mass]
    refine ⟨u, hu, ?_⟩
    intro v
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have he' := he v
    simp only [add_apply, smul_apply, smul_eq_mul] at he' ⊢
    rw [Complex.ofReal_inv, Complex.ofReal_div]
    calc
      _ = (P v u + (s : ℂ) * Q v u) / (s : ℂ) := by field_simp; ring
      _ = _ := by rw [he']; ring
  obtain ⟨F, hF, hFf, l, hl, hlim⟩ := (hasLocalAnalyticWeakClusters_identity D k j).continue_with_endpoint_limit
    hI (identityAdmissible_isUpperSet D) hP hQ hpos (freeFibreForm_nonneg k) hgraph hJ hEndpoint
    hzero tendsto_inv_atTop_zero tendsto_const_nhds hscale hab hsub hf
  refine ⟨F, hF, hFf, l, ?_, hlim⟩
  change l + M ∈ weakEnergiesOfForm (Q' + ((0 : ℝ) : ℂ) • P) at hl
  have hqzero : Q' + (0 : ℂ) • P = Q' := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro u
    simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
  rw [Complex.ofReal_zero, hqzero] at hl
  exact mem_weakEnergies_add_mass.mp hl

/-- Common energies of the two physical identity-shift fibres. -/
def identityComparison (D : Coefficients n) (j : Fin n) : Set (ℝ × ℝ) :=
  comparisonSet (identityAdmissible D) (identityWeakEnergies D 0) (identityWeakEnergies D (axialPhase j))

/-- Parameters and energies of flat bands for the identity perturbation. -/
def identityFlatPairs (D : Coefficients n) : Set (ℝ × ℝ) :=
  flatPairs (identityAdmissible D) (identityWeakEnergies D)

/-- The comparison and flat-pair conclusions of Theorem 1 for `A + s I`. -/
theorem identity_perturbation_theorem (D : Coefficients n) (j : Fin n) :
    (∀ p : ℝ × ℝ, p.1 ∈ identityAdmissible D → ∃ U ∈ 𝓝 p,
      (identityComparison D j ∩ U).Finite ∧ (identityFlatPairs D ∩ U).Finite) ∧
    (∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ identityAdmissible D → BddBelow W → BddAbove W →
      (identityComparison D j ∩ (J ×ˢ W)).Finite ∧ (identityFlatPairs D ∩ (J ×ˢ W)).Finite) ∧
    (Prod.fst '' identityComparison D j).Countable ∧ (Prod.fst '' identityFlatPairs D).Countable := by
  let I := identityAdmissible D
  let E (k : Fin n → ℝ) := AffineFibre.weakEnergies (identityBase D k) (freeFibreForm k)
  have hI := identityAdmissible_isOpen D
  have hgraph (k : Fin n → ℝ) : IsClosed {p : I × ℝ | p.2 ∈ E k p.1.val} :=
    AffineFibre.isClosed_weakEnergyGraph _ _ _ (fun _ hs => identity_regularAt D k j hs)
  have hsep : HaveDistinctLocalBranches I (E 0) (E (axialPhase j)) :=
    distinctLocalBranches_of_disjoint_endpoint_limits (freeWeakEnergies_disjoint j)
      (fun _ _ hab hsub f hf => identity_continue_to_free D 0 j hab hsub hf)
      (fun _ _ hab hsub f hf => identity_continue_to_free D (axialPhase j) j hab hsub hf)
  have hshifted := locallyFinite_comparison_of_clusters
    (hasOpenComparisonComplement_of_isClosedGraph hI (hgraph 0) (hgraph (axialPhase j)))
    (hasLocalAnalyticWeakClusters_identity D 0 j).toClusters
    (hasLocalAnalyticWeakClusters_identity D (axialPhase j) j).toClusters hsep
  have hlocal : ∀ p : ℝ × ℝ, p.1 ∈ I → ∃ U ∈ 𝓝 p, (identityComparison D j ∩ U).Finite :=
    locallyFinite_of_energy_shift (commonMassShift D) hshifted (fun p hp =>
      ⟨hp.1, (mem_identityWeakEnergies_shifted D 0).2 hp.2.1,
        (mem_identityWeakEnergies_shifted D (axialPhase j)).2 hp.2.2⟩)
  have hsub : identityFlatPairs D ⊆ identityComparison D j := flatPairs_subset_comparisonSet _ _ 0 (axialPhase j)
  obtain ⟨hfin, hcnt⟩ := finite_bdd_rectangles_and_countable_of_locallyFinite hI
    (fun _ hp => ⟨hp.1, trivial⟩) hlocal
  refine ⟨?_, ?_, hcnt, hcnt.mono (image_mono hsub)⟩
  · intro p hp
    obtain ⟨U, hU, hfinU⟩ := hlocal p hp
    exact ⟨U, hU, hfinU, hfinU.subset (inter_subset_inter_left _ hsub)⟩
  · intro J W hJ hJI hwl hwu
    have hh := hfin hJ hJI hwl hwu
    exact ⟨hh, hh.subset (inter_subset_inter_left _ hsub)⟩

end FlatBands.TorusFibre
