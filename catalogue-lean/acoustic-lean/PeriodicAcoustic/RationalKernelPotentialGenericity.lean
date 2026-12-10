import PeriodicAcoustic.UniformRationalKernelBoundedPotential
import PeriodicAcoustic.UniformBoundedPotentialAxialRebase

/-! Full admissible-domain collision countability for a fixed bounded
self-adjoint potential and a rational-kernel constant increment. -/

open Set Filter MeasureTheory Matrix
open scoped Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem exists_rat_mem_lt {D : Set ℝ} (hD : IsOpen D) {s : ℝ} (hs : s ∈ D) :
    ∃ q : ℚ, (q : ℝ) ∈ D ∧ (q : ℝ) < s := by
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hD.mem_nhds hs)
  obtain ⟨q,hql,hqs⟩ := exists_rat_btwn hlu.1
  exact ⟨q,hsub ⟨hql,hqs.trans hlu.2⟩,hqs⟩

/-- If a fixed relation has finitely many coincidence parameters in each
compact window strictly above an admissible reference point, its total
coincidence set on the open admissible domain is countable. -/
theorem countable_collisions_of_compact_finite (D : Set ℝ) (hD : IsOpen D) (P : ℝ → ℝ → Prop)
    (hfinite : ∀ (J : Set ℝ) (H t : ℝ), IsCompact J → J ⊆ Ioi t → t ∈ D →
      {s ∈ J | ∃ E ≤ H, P s E}.Finite) :
    {s ∈ D | ∃ E, P s E}.Countable := by
  classical
  let S (q r : ℚ) (n : ℕ) : Set ℝ :=
    if (q : ℝ) ∈ D ∧ (q : ℝ) < (r : ℝ) then
      {s ∈ Icc (r : ℝ) (n : ℝ) | ∃ E ≤ (n : ℝ), P s E} else ∅
  have hS (q r : ℚ) (n : ℕ) : (S q r n).Countable := by
    by_cases h : (q : ℝ) ∈ D ∧ (q : ℝ) < (r : ℝ)
    · have hJ : Icc (r : ℝ) (n : ℝ) ⊆ Ioi (q : ℝ) := fun _ hs => h.2.trans_le hs.1
      simpa only [S,ite_eq_left h] using (hfinite _ _ _ isCompact_Icc hJ h.1).countable
    · simpa only [S,ite_eq_right h] using (countable_empty : (∅ : Set ℝ).Countable)
  apply (countable_iUnion fun q : ℚ => countable_iUnion fun r : ℚ => countable_iUnion fun n : ℕ => hS q r n).mono
  rintro s ⟨hs,E,hP⟩
  obtain ⟨q,hq,hqs⟩ := exists_rat_mem_lt hD hs
  obtain ⟨r,hqr,hrs⟩ := exists_rat_btwn hqs
  obtain ⟨n,hn⟩ := exists_nat_gt (max s E)
  refine mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨r,mem_iUnion.mpr ⟨n,?_⟩⟩⟩
  simpa only [S,ite_eq_left (show (q : ℝ) ∈ D ∧ (q : ℝ) < (r : ℝ) from ⟨hq,hqr⟩)] using
    (show s ∈ {s ∈ Icc (r : ℝ) (n : ℝ) | ∃ E ≤ (n : ℝ), P s E} from
      ⟨⟨hrs.le,(le_max_left s E).trans hn.le⟩,E,(le_max_right s E).trans hn.le,hP⟩)

private theorem collisions_finite_on_admissible_compact (D : Set ℝ) (hD : IsOpen D) (P : ℝ → ℝ → Prop)
    (hfinite : ∀ (J : Set ℝ) (H t : ℝ), IsCompact J → J ⊆ Ioi t → t ∈ D →
      {s ∈ J | ∃ E ≤ H, P s E}.Finite)
    (J : Set ℝ) (H : ℝ) (hJ : IsCompact J) (hJD : J ⊆ D) :
    {s ∈ J | ∃ E ≤ H, P s E}.Finite := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨s,hs⟩ := hJ.exists_isLeast hne
  obtain ⟨q,hq,hqs⟩ := exists_rat_mem_lt hD (hJD hs.1)
  exact hfinite J H q hJ (fun _ hj => hqs.trans_le (hs.2 hj)) hq

/-- A common comparison phase works over the full admissible scale domain.
The parameters allowing a shared energy are countable, and only finitely many
occur on any compact admissible set below a prescribed energy ceiling. -/
theorem rationalKernelPotential_collisions_countable_in_open
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0) (hker : HasRationalKernel Q)
    (k₀ : Phase) (O : Set Phase) (hO : IsOpen O) (hO₀ : O.Nonempty) :
    let B := constantIncrementField Q hQ
    let D := constantAdjustmentDomain A Q (real_psd_symmetric hQ)
    ∃ k ∈ O, ({s ∈ D | ∃ E, PresentWithPotential (affineField A B s) W k₀ E ∧
        PresentWithPotential (affineField A B s) W k E}.Countable) ∧
      ∀ (J : Set ℝ) (H : ℝ), IsCompact J → J ⊆ D →
        {s ∈ J | ∃ E ≤ H, PresentWithPotential (affineField A B s) W k₀ E ∧
          PresentWithPotential (affineField A B s) W k E}.Finite := by
  dsimp only
  let B := constantIncrementField Q hQ
  let D := constantAdjustmentDomain A Q (real_psd_symmetric hQ)
  have hD : IsOpen D := constantAdjustmentDomain_isOpen A Q (real_psd_symmetric hQ)
  obtain ⟨k,hk,hpanel⟩ := uniform_rationalKernel_count_and_clearance_on_admissible_compact
    Q hQ hQ₀ hker k₀ O hO hO₀
  obtain ⟨M₀,hM₀⟩ := hA.bound
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (i j : Fin 3) : ∀ᵐ x : Cell ∂volume, |A x i j| ≤ M :=
    (hM₀ i j).mono fun _ hx => hx.trans (le_max_left _ _)
  let P (s E : ℝ) := PresentWithPotential (affineField A B s) W k₀ E ∧
    PresentWithPotential (affineField A B s) W k E
  have hfinite (J : Set ℝ) (H t : ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (ht : t ∈ D) :
      {s ∈ J | ∃ E ≤ H, P s E}.Finite := by
    obtain ⟨a,ha,hell⟩ := ht
    obtain ⟨_,hN,_⟩ := hpanel (V₀ := ‖W‖) ha hM (norm_nonneg _) J (Iic H) hJ hJt Subset.rfl
    exact finite_of_encard_le_coe (hN A hA W hAs hell hbound hWs le_rfl)
  exact ⟨k,hk,countable_collisions_of_compact_finite D hD P hfinite,
    collisions_finite_on_admissible_compact D hD P hfinite⟩

/-- Flat energies for the weak fibres with potential can occur at only
countably many admissible values of the constant increment. -/
theorem rationalKernelPotential_flat_parameters_countable
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.PosSemidef) (hQ₀ : Q ≠ 0) (hker : HasRationalKernel Q) :
    {s ∈ constantAdjustmentDomain A Q (real_psd_symmetric hQ) |
      ∃ E, ∀ k : Phase, PresentWithPotential (affineField A (constantIncrementField Q hQ) s) W k E}.Countable := by
  obtain ⟨k,_,hc,_⟩ := rationalKernelPotential_collisions_countable_in_open A hA hAs W hWs
    Q hQ hQ₀ hker 0 univ isOpen_univ univ_nonempty
  refine hc.mono ?_
  rintro s ⟨hs,E,hP⟩
  exact ⟨hs,E,hP 0,hP k⟩

/-- For the single-entry adjustment the prescribed periodic and axial
antiperiodic phases have only countably many common-energy parameters.
Each compact admissible parameter window has finitely many below any
energy ceiling. The result allows a bounded self-adjoint potential. -/
theorem axialPotential_collisions_countable_and_finite
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i l, A x i l = A x l i)
    (W : CellL2 →L[ℂ] CellL2) (hWs : IsSelfAdjoint W) (j : Fin 3) :
    let K := axialStiffnessField j
    let D := axialAdjustmentDomain A j
    let C (s E : ℝ) := PresentWithPotential (affineField A K s) W 0 E ∧
      PresentWithPotential (affineField A K s) W (axialComparisonPhase j) E
    ({s ∈ D | ∃ E, C s E}.Countable) ∧
      ∀ (J : Set ℝ) (H : ℝ), IsCompact J → J ⊆ D → {s ∈ J | ∃ E ≤ H, C s E}.Finite := by
  dsimp only
  let K := axialStiffnessField j
  let D := axialAdjustmentDomain A j
  let C (s E : ℝ) := PresentWithPotential (affineField A K s) W 0 E ∧
    PresentWithPotential (affineField A K s) W (axialComparisonPhase j) E
  have hD : IsOpen D := axialAdjustmentDomain_isOpen A j
  have hfinite (J : Set ℝ) (H t : ℝ) (hJ : IsCompact J) (hJt : J ⊆ Ioi t) (ht : t ∈ D) :
      {s ∈ J | ∃ E ≤ H, C s E}.Finite := by
    obtain ⟨a,ha,hell⟩ := ht
    let A' := affineField A K t
    have hA' : BoundedField A' := affineField_bounded A K hA (axialStiffnessField_bounded j) t
    have hAs' (x : Cell) (i l : Fin 3) : A' x i l = A' x l i := by
      simp only [A',K,affineField,hAs x i l,axialStiffnessField_symmetric j x i l]
    obtain ⟨M₀,hM₀⟩ := hA'.bound
    let M := max M₀ 0
    have hM : 0 ≤ M := le_max_right _ _
    have hbound (i l : Fin 3) : ∀ᵐ x : Cell ∂volume, |A' x i l| ≤ M :=
      (hM₀ i l).mono fun _ hx => hx.trans (le_max_left _ _)
    let T (s : ℝ) := s-t
    have hTcont : Continuous T := continuous_id.sub continuous_const
    have hTinj : Function.Injective T := fun _ _ h => sub_left_inj.mp h
    have hwithin : T '' J ⊆ Ioi (-a) := by
      rintro _ ⟨s,hs,rfl⟩
      have hst : t < s := hJt hs
      change -a < s-t
      linarith only [ha,hst]
    obtain ⟨_,hN,_⟩ := uniform_measurable_axial_potential_count_and_clearance_on_admissible_compact
      j ha hM (norm_nonneg W) (T '' J) (Iic H) (hJ.image hTcont) hwithin Subset.rfl
    have htrans (s : ℝ) : affineField A' K (T s) = affineField A K s := by
      change affineField (affineField A K t) K (s-t) = affineField A K s
      rw [affineField_translate, show t+(s-t)=s by ring]
    apply Set.Finite.of_finite_image (f := T) _ hTinj.injOn
    apply (finite_of_encard_le_coe (hN A' hA' W hAs' hell hbound hWs le_rfl)).subset
    rintro _ ⟨s,⟨hs,E,hE,h₀,h₁⟩,rfl⟩
    exact ⟨⟨s,hs,rfl⟩,E,hE,(htrans s).symm ▸ h₀,(htrans s).symm ▸ h₁⟩
  exact ⟨countable_collisions_of_compact_finite D hD C hfinite,
    collisions_finite_on_admissible_compact D hD C hfinite⟩

end PeriodicAcoustic
