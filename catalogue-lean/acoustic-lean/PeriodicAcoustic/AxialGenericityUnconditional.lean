import PeriodicAcoustic.LargeAxialCollision
import PeriodicAcoustic.AffineCollisionContinuation

/-! Class 196 on the full domain of ellipticity for a single varied diagonal entry. -/

noncomputable section

open Set Filter
open scoped Topology

namespace PeriodicAcoustic

/-- All real adjustments preserving a positive ellipticity floor. -/
def axialAdjustmentDomain (A : Field) (j : Fin 3) : Set ℝ :=
  {s | ∃ a > 0, RealElliptic (affineField A (axialStiffnessField j) s) a}

theorem affineField_translate (A B : Field) (q d : ℝ) :
    affineField (affineField A B q) B d = affineField A B (q+d) := by
  funext x i l; dsimp [affineField]; ring

theorem axialAdjustmentDomain_isOpen (A : Field) (j : Fin 3) : IsOpen (axialAdjustmentDomain A j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro s ⟨a,ha,hell⟩
  have hb (x : Cell) (v : Phase) : |∑ i, ∑ l, axialStiffnessField j x i l * (v i*v l)| ≤ 1*(∑ i, v i^2) := by
    rw [axialStiffnessField_real_pairing,abs_of_nonneg (sq_nonneg _),one_mul]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
  filter_upwards [eventually_affine_elliptic_of_pointwise_quadratic A (axialStiffnessField j) s a 1
    ha zero_le_one hell hb] with t ht
  exact ⟨a/2,half_pos ha,ht⟩

theorem axialAdjustmentDomain_upward (A : Field) (j : Fin 3) {s t : ℝ}
    (hs : s ∈ axialAdjustmentDomain A j) (hst : s ≤ t) : t ∈ axialAdjustmentDomain A j := by
  obtain ⟨a,ha,hae⟩ := hs
  refine ⟨a,ha,?_⟩
  have ht := axial_add_nonneg_elliptic _ hae j (sub_nonneg.mpr hst)
  change RealElliptic (affineField (affineField A (axialStiffnessField j) s) (axialStiffnessField j) (t-s)) a at ht
  simpa only [affineField_translate,add_sub_cancel] using ht

/-- A nonempty ellipticity domain is an open half-line with finite endpoint.
Testing at a coordinate unit vector bounds the endpoint from below. -/
theorem axialAdjustmentDomain_eq_open_ray (A : Field) (j : Fin 3)
    (hne : (axialAdjustmentDomain A j).Nonempty) :
    axialAdjustmentDomain A j = Ioi (sInf (axialAdjustmentDomain A j)) := by
  let J := axialAdjustmentDomain A j
  have hlow : BddBelow J := by
    refine ⟨-A 0 j j,?_⟩
    rintro s ⟨a,ha,h⟩
    let v (i : Fin 3) : ℝ := if i = j then 1 else 0
    have he := h 0 v
    simp [v,affineField,axialStiffnessField,mul_ite] at he
    linarith
  ext s
  constructor
  · intro hs
    obtain ⟨b,c,hbc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((axialAdjustmentDomain_isOpen A j).mem_nhds hs)
    obtain ⟨t,hbt,hts⟩ := exists_between hbc.1
    exact (csInf_le hlow (hsub ⟨hbt,hts.trans hbc.2⟩)).trans_lt hts
  · intro hs
    obtain ⟨t,ht,hts⟩ := exists_lt_of_csInf_lt hne hs
    exact axialAdjustmentDomain_upward A j ht hts.le

private theorem axial_path_symmetric (A : Field) (hs : ∀ x i l, A x i l = A x l i)
    (j : Fin 3) (s : ℝ) (x : Cell) (i l : Fin 3) :
    affineField A (axialStiffnessField j) s x i l = affineField A (axialStiffnessField j) s x l i := by
  simp only [affineField,hs x i l,axialStiffnessField_symmetric j x i l]

/-- On the entire domain of ellipticity, including negative adjustments,
only countably many parameters share even one energy at the two fixed phases. -/
theorem axialAdjustment_collisions_countable (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i l, A x i l = A x l i) (j : Fin 3) :
    {s ∈ axialAdjustmentDomain A j | ∃ E, Present (affineField A (axialStiffnessField j) s) 0 E ∧
      Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.Countable := by
  classical
  let J := axialAdjustmentDomain A j
  let P := axialStiffnessField j
  let bad (s : ℝ) := ∃ E, Present (affineField A P s) 0 E ∧ Present (affineField A P s) (axialComparisonPhase j) E
  let Z (q : ℚ) : Set ℝ := if (q : ℝ) ∈ J then {s | (q : ℝ) < s ∧ bad s} else ∅
  have hZ (q : ℚ) : (Z q).Countable := by
    by_cases hq : (q : ℝ) ∈ J
    · obtain ⟨a,ha,had⟩ := (show ∃ a > 0, RealElliptic (affineField A P q) a from hq)
      have hr := positiveAxialAdjustment_collisions_countable (affineField A P q)
        (affineField_bounded A P hA (axialStiffnessField_bounded j) q) (axial_path_symmetric A hsym j q) ha had j
      apply (hr.image ((q : ℝ)+·)).mono
      intro s hs
      change s ∈ (if (q : ℝ) ∈ J then {t | (q : ℝ)<t ∧ bad t} else ∅) at hs
      simp [hq] at hs
      refine ⟨s-q,⟨sub_pos.mpr hs.1,?_⟩,by ring⟩
      simpa only [P,affineField_translate,add_sub_cancel] using hs.2
    · simp [Z,hq]
  apply (countable_iUnion hZ).mono
  rintro s ⟨hs,hb⟩
  obtain ⟨b,c,hbc,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((axialAdjustmentDomain_isOpen A j).mem_nhds hs)
  obtain ⟨q,hbq,hqs⟩ := exists_rat_btwn hbc.1
  have hq : (q : ℝ) ∈ J := hsub ⟨hbq,hqs.trans hbc.2⟩
  exact mem_iUnion.mpr ⟨q,by simpa [Z,hq] using And.intro hqs hb⟩

/-- A flat energy is present at both comparison phases, so exceptionality for
flat bands is also countable on the full ellipticity domain. -/
theorem axialAdjustment_flat_parameters_countable (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i l, A x i l = A x l i) (j : Fin 3) :
    {s ∈ axialAdjustmentDomain A j | ¬ NoFlatOn (affineField A (axialStiffnessField j) s) univ}.Countable := by
  apply (axialAdjustment_collisions_countable A hA hsym j).mono
  rintro s ⟨hs,hbad⟩
  refine ⟨hs,?_⟩
  by_contra hno
  exact hbad (SeparatedFibres.noFlatOn (fun E hE => hno ⟨E,hE⟩))

/-- A compact admissible parameter interval contains just finitely many
collisions below any prescribed energy ceiling. -/
theorem axialAdjustment_collisions_finite_below (A : Field) (hA : BoundedField A)
    (hsym : ∀ x i l, A x i l = A x l i) (j : Fin 3) (s₀ s₁ M : ℝ)
    (hI : Icc s₀ s₁ ⊆ axialAdjustmentDomain A j) :
    {s ∈ Icc s₀ s₁ | ∃ E ≤ M, Present (affineField A (axialStiffnessField j) s) 0 E ∧
      Present (affineField A (axialStiffnessField j) s) (axialComparisonPhase j) E}.Finite := by
  let P := axialStiffnessField j
  let K := Icc s₀ s₁ ×ˢ Icc 0 M
  have h := affine_two_phase_collision_finite_on_compact A P hA (axialStiffnessField_bounded j) 0
    (axialComparisonPhase j) (K := K) (isCompact_Icc.prod isCompact_Icc)
    (fun p hp => (axialAdjustmentDomain_isOpen A j).mem_nhds (hI hp.1))
    (fun _ h => h.2.1) (fun _ h => h) (fun t _ => axial_path_symmetric A hsym j t)
    (axialAdjustment_collisions_countable A hA hsym j)
  apply h.subset
  rintro s ⟨hs,E,hEM,hk,hl⟩
  obtain ⟨a,ha,hell⟩ := hI hs
  have hE := present_nonneg ha.le (affineField_bounded A P hA (axialStiffnessField_bounded j) s) hell hk
  exact ⟨(s,E),⟨⟨hs,hE,hEM⟩,hk,hl⟩,rfl⟩

end PeriodicAcoustic
