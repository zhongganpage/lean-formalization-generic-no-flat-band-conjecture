import FlatBands.LocalComparison
import FlatBands.TorusEnergy
import FlatBands.WeakBranches

open Set Filter
open scoped Topology

namespace FlatBands.TorusFibre
open FourierTorus

variable {n : ℕ}

/-- The shifted energies used for continuing an eigenvalue branch. -/
def shiftedWeakEnergies (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) (s : ℝ) : Set ℝ :=
  {E | E - commonMassShift D ∈ weakEnergies D k j s}

/-- Local analytic eigenpairs for the physical one-entry pencil. -/
def HasAnalyticWeakClusters (D : Coefficients n) (k : Fin n → ℝ) (j : Fin n) : Prop :=
  HasLocalAnalyticWeakClusters (blochForm D k + (commonMassShift D : ℂ) • massForm)
    (axialForm k j) (shiftedWeakEnergies D k j) (admissible D j)

theorem HasAnalyticWeakClusters.continue_with_axial_slope
    {D : Coefficients n} {k : Fin n → ℝ} {j : Fin n} (h : HasAnalyticWeakClusters D k j)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ admissible D j) {f : ℝ → ℝ}
    (hf : IsAnalyticBranchOn (shiftedWeakEnergies D k j) (Ioo a b) f) :
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Ioi a) ∧ EqOn F f (Ioo a b) ∧
      ∃ l ∈ axialSpectrum (k j), Tendsto (fun s => F s / s) atTop (𝓝 l) := by
  let I := admissible D j
  let M := commonMassShift D
  let P := blochForm D k + (M : ℂ) • massForm
  let Q := axialForm k j
  have hHerm (s : ℝ) (v u : H1Torus n) :
      P v u + (s : ℂ) * Q v u = star (P u v + (s : ℂ) * Q u v) := by
    simpa only [shiftedBlochForm_eq_affine, add_apply,
      smul_apply, smul_eq_mul, P, Q, M] using
      (shiftedBlochForm_hermitian D k j M s v u).symm
  have hP (v u : H1Torus n) : P v u = star (P u v) := by simpa using hHerm 0 v u
  have hQ (v u : H1Torus n) : Q v u = star (Q u v) := by
    have hh := hHerm 1 v u
    simp only [Complex.ofReal_one, one_mul, star_add, ← hP v u] at hh
    exact add_left_cancel hh
  have hpos (s : ℝ) (hs : s ∈ I) : ∃ c > 0, ∀ u, c * ‖u‖ ^ 2 ≤ (P u u + (s : ℂ) * Q u u).re := by
    simpa only [shiftedBlochForm_eq_affine, add_apply,
      smul_apply, smul_eq_mul, P, Q, M] using
      exists_coercive_commonMassShift D k j hs
  have hQpos : ∀ u, 0 ≤ (Q u u).re := axialForm_nonneg k j
  have hI : IsOpen I := admissible_isOpen D j
  have htail : Ioi a ⊆ I := by
    intro s hs
    obtain ⟨t, hat, ht⟩ := exists_between (lt_min hs hab)
    exact (admissible_isUpperSet D j) (ht.trans_le (min_le_left _ _)).le
      (hsub ⟨hat, ht.trans_le (min_le_right _ _)⟩)
  have hbase (u : H1Torus n) : 0 ≤ (P u u + (a : ℂ) * Q u u).re := by
    have hclosed : IsClosed {s : ℝ | 0 ≤ (P u u + (s : ℂ) * Q u u).re} :=
      isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)))
    have hsub' : Ioo a b ⊆ {s : ℝ | 0 ≤ (P u u + (s : ℂ) * Q u u).re} := by
      intro s hs
      obtain ⟨c, hc, hco⟩ := hpos s (hsub hs)
      exact (mul_nonneg hc.le (sq_nonneg ‖u‖)).trans (hco u)
    apply closure_minimal hsub' hclosed
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  change HasLocalAnalyticWeakClusters P Q (shiftedWeakEnergies D k j) I at h
  obtain ⟨F, hF, hFf⟩ := analyticBranch_continue_right (base := a) le_rfl hab
    (h.toClusters.restrict isOpen_Ioi htail)
    (fun s hs f E hl he => mem_energy_of_tendsto_left hI
      (isClosed_shiftedWeakEnergyGraph D k j M) (htail hs) hl he)
    (by
      intro e g hg s hs
      obtain ⟨u, hu, hd⟩ := h.derivative_weak_vector isOpen_Ioo
        (fun _ ht => htail ht.1) hP hQ hg hs
      exact affine_branch_derivative_bounds hbase hQpos hu hd) hf
  obtain ⟨c, hc⟩ := exists_gt a
  obtain ⟨d, hd, hco⟩ := hpos c (htail hc)
  refine ⟨F, hF.1, hFf, axial_slope_of_weak_branch_on_ray j (k j) P Q F hd hco hQpos ?_
    (qAxial_re_sub_inner_eq_tsum k j)⟩
  intro t ht
  exact h.derivative_weak_vector isOpen_Ioi htail hP hQ hF (hc.trans ht)

/-- The second comparison phase changes the boundary condition in direction `j`. -/
noncomputable def axialPhase (j : Fin n) : Fin n → ℝ := fun i => if i = j then Real.pi else 0

/-- The two unshifted physical fibres compared in Theorem 1. -/
def axialComparison (D : Coefficients n) (j : Fin n) : Set (ℝ × ℝ) :=
  comparisonSet (admissible D j) (weakEnergies D 0 j) (weakEnergies D (axialPhase j) j)

/-- Energies present at every phase of the weak fibre problem. -/
def axialFlatPairs (D : Coefficients n) (j : Fin n) : Set (ℝ × ℝ) :=
  flatPairs (admissible D j) (fun k : Fin n → ℝ => weakEnergies D k j)

/-- The physical one-entry conclusion, given local analytic eigenpairs at the
two comparison phases. -/
theorem oneEntry_conclusion_of_analyticWeakClusters (D : Coefficients n) (j : Fin n)
    (hL : HasAnalyticWeakClusters D 0 j) (hR : HasAnalyticWeakClusters D (axialPhase j) j) :
    (∀ p : ℝ × ℝ, p.1 ∈ admissible D j → ∃ U ∈ 𝓝 p, (axialComparison D j ∩ U).Finite) ∧
    (∀ ⦃J W : Set ℝ⦄, IsCompact J → J ⊆ admissible D j → BddBelow W → BddAbove W →
      (axialComparison D j ∩ (J ×ˢ W)).Finite) ∧
    (Prod.fst '' axialComparison D j).Countable ∧
    axialFlatPairs D j ⊆ axialComparison D j ∧
    (Prod.fst '' axialFlatPairs D j).Countable := by
  let I := admissible D j
  let M := commonMassShift D
  let L := shiftedWeakEnergies D 0 j
  let R := shiftedWeakEnergies D (axialPhase j) j
  let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + M)
  have hI := admissible_isOpen D j
  have hgap : HasOpenComparisonComplement I L R := hasOpenComparisonComplement_of_isClosedGraph hI
    (isClosed_shiftedWeakEnergyGraph D 0 j M) (isClosed_shiftedWeakEnergyGraph D (axialPhase j) j M)
  have hsep : HaveDistinctLocalBranches I L R := distinctLocalBranches_of_axial_continuation
    (fun _ _ hab hsub f hf => by simpa using hL.continue_with_axial_slope hab hsub hf)
    (fun _ _ hab hsub g hg => by simpa [axialPhase] using hR.continue_with_axial_slope hab hsub hg)
  have hloc := locallyFinite_comparison_of_clusters hgap hL.toClusters hR.toClusters hsep
  have hshift : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hinj : Function.Injective shift := by
    intro p q h
    have h₁ : (shift p).1 = (shift q).1 := congrArg Prod.fst h
    have h₂ : (shift p).2 = (shift q).2 := congrArg Prod.snd h
    exact Prod.ext h₁ (add_right_cancel h₂)
  have hmap (p : ℝ × ℝ) (hp : p ∈ axialComparison D j) : shift p ∈ comparisonSet I L R := by
    exact ⟨hp.1, by simpa [shift, L, M, shiftedWeakEnergies] using hp.2.1,
      by simpa [shift, R, M, shiftedWeakEnergies] using hp.2.2⟩
  have hlocal (p : ℝ × ℝ) (hp : p.1 ∈ I) : ∃ U ∈ 𝓝 p, (axialComparison D j ∩ U).Finite := by
    obtain ⟨U, hU, hfin⟩ := hloc (shift p) hp
    refine ⟨shift ⁻¹' U, hshift.continuousAt.preimage_mem_nhds hU, ?_⟩
    exact (hfin.preimage hinj.injOn).subset (fun q hq => ⟨hmap q hq.1, hq.2⟩)
  have hcount : (Prod.fst '' axialComparison D j).Countable := by
    apply Set.Countable.image
    exact countable_of_finite_rectangles hI (fun _ hp => ⟨hp.1, trivial⟩)
      (fun {_ _} hJ hJI hW => finite_rectangles_of_locallyFinite hlocal hJ hJI hW)
  have hsub : axialFlatPairs D j ⊆ axialComparison D j :=
    flatPairs_subset_comparisonSet _ _ 0 (axialPhase j)
  refine ⟨hlocal, ?_, hcount, hsub, hcount.mono (image_mono hsub)⟩
  intro J W hJ hJI hBelow hAbove
  obtain ⟨l, hl⟩ := hBelow
  obtain ⟨u, hu⟩ := hAbove
  exact (finite_rectangles_of_locallyFinite hlocal hJ hJI (isCompact_Icc (a := l) (b := u))).subset
    (fun p hp => ⟨hp.1, hp.2.1, hl hp.2.2, hu hp.2.2⟩)

end FlatBands.TorusFibre
