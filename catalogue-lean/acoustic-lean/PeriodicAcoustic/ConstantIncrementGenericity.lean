import PeriodicAcoustic.PositiveIncrementCollision
import PeriodicAcoustic.ConstantIncrementDrift
import PeriodicAcoustic.CompactSpectralSeparation
import PeriodicAcoustic.AxialGenericityUnconditional

/-! Generic no-flat-band exclusion for constant nonnegative increments
with separated quadratic momentum spectra. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace PeriodicAcoustic

/-- The positive adjustment along a constant PSD matrix with compact
either-set gaps at two phases has countably many common-energy parameters. -/
theorem positiveConstantAdjustment_collisions_countable (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) {a : ℝ} (ha : 0 < a) (hell : RealElliptic A a)
    (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (hPSD : RealElliptic (constantTensor K hK).field 0) (k₀ k₁ : Phase)
    (hgap : ∀ M > 0, ∃ δ > 0, ∀ E ∈ Icc 0 M,
      eitherSpectralGap (range (constantModeEnergy K k₀)) (range (constantModeEnergy K k₁)) E δ) :
    {s ∈ Ioi (0 : ℝ) | ∃ E, Present (affineField A (constantTensor K hK).field s) k₀ E ∧
      Present (affineField A (constantTensor K hK).field s) k₁ E}.Countable := by
  let P := (constantTensor K hK).field
  have hPs (x : Cell) (i j : Fin 3) : P x i j = P x j i := by
    simpa only [P, constantTensor_field] using hK i j
  obtain ⟨C₀,hC₀,hd₀⟩ := constantIncrement_rescaled_local_collision_drift K hK hPSD A hA hAs ha hell k₀
  obtain ⟨C₁,hC₁,hd₁⟩ := constantIncrement_rescaled_local_collision_drift K hK hPSD A hA hAs ha hell k₁
  let C := max C₀ C₁
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  apply positiveIncrement_collisions_countable_of_drift A P hA
    (constantTensor K hK).boundedField ha hell hPSD hAs hPs k₀ k₁
  intro M hM
  obtain ⟨δ,hδ,hδM⟩ := hgap M hM
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro r E hr hEr hEM
  have hcoef (b : ℝ) (hb : 0 < b) (hbC : b ≤ C) (z : ℝ) (hz : z ≤ r) :
      (δ/C)/r*(r-z) ≤ (δ/b)/r*(r-z) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hδ.le hb hbC) hr.le) (sub_nonneg.mpr hz)
  rcases hδM E ⟨hr.le.trans hEr,hEM⟩ with h₀ | h₁
  · have hg (n : Index) : δ ≤ |constantModeEnergy K k₀ n - E| := h₀ _ ⟨n,rfl⟩
    filter_upwards [hd₀ r E δ hr hEr hδ hg] with p hp hpr hP _
    exact (hcoef C₀ hC₀ (le_max_left _ _) _ hpr).trans (hp hpr hP)
  · have hg (n : Index) : δ ≤ |constantModeEnergy K k₁ n - E| := h₁ _ ⟨n,rfl⟩
    filter_upwards [hd₁ r E δ hr hEr hδ hg] with p hp hpr _ hP
    exact (hcoef C₁ hC₁ (le_max_right _ _) _ hpr).trans (hp hpr hP)

/-- Admissible adjustment parameters for a constant symmetric matrix. -/
def constantAdjustmentDomain (A : Field) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i) : Set ℝ :=
  {s | ∃ a > 0, RealElliptic (affineField A (constantTensor K hK).field s) a}

theorem constantAdjustmentDomain_isOpen (A : Field) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i) :
    IsOpen (constantAdjustmentDomain A K hK) := by
  let P := (constantTensor K hK).field
  let b := ∑ i, ∑ j, |K i j|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbound (x : Cell) (i j : Fin 3) : |P x i j| ≤ b := by
    simp only [P, constantTensor_field, b]
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (K i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (K i j)) (Finset.mem_univ i))
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨a,ha,hell⟩
  filter_upwards [eventually_affine_elliptic_of_pointwise_quadratic A P s a (3*b) ha (by positivity) hell
    (quadratic_abs_le_of_entry_bound P b hb hbound)] with t ht
  exact ⟨a/2, by positivity, ht⟩

/-- The positive-ray result covers the whole admissible region by
countably many translations with rational admissible starting points. -/
theorem constantAdjustment_collisions_countable (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (hPSD : RealElliptic (constantTensor K hK).field 0) (k₀ k₁ : Phase)
    (hgap : ∀ M > 0, ∃ δ > 0, ∀ E ∈ Icc 0 M,
      eitherSpectralGap (range (constantModeEnergy K k₀)) (range (constantModeEnergy K k₁)) E δ) :
    {s ∈ constantAdjustmentDomain A K hK | ∃ E, Present (affineField A (constantTensor K hK).field s) k₀ E ∧
      Present (affineField A (constantTensor K hK).field s) k₁ E}.Countable := by
  classical
  let P := (constantTensor K hK).field
  let J := constantAdjustmentDomain A K hK
  let B (q : ℚ) : Set ℝ := if (q : ℝ) ∈ J then
    (fun d : ℝ => (q : ℝ)+d) ''
      {d ∈ Ioi (0 : ℝ) | ∃ E, Present (affineField (affineField A P q) P d) k₀ E ∧
        Present (affineField (affineField A P q) P d) k₁ E} else ∅
  have hB (q : ℚ) : (B q).Countable := by
    by_cases hq : (q : ℝ) ∈ J
    · have hq' := hq
      obtain ⟨a,ha,hell⟩ := hq'
      have hsym (x : Cell) (i j : Fin 3) : affineField A P q x i j = affineField A P q x j i := by
        simp only [affineField,P,constantTensor_field,hAs x i j,hK i j]
      have hc := positiveConstantAdjustment_collisions_countable (affineField A P q)
        (affineField_bounded A P hA (constantTensor K hK).boundedField _) hsym ha hell K hK hPSD k₀ k₁ hgap
      simpa only [B, hq, ite_true] using hc.image (fun d : ℝ => (q : ℝ)+d)
    · simp [B,hq]
  apply (countable_iUnion hB).mono
  rintro s ⟨hs,E,h₀,h₁⟩
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((constantAdjustmentDomain_isOpen A K hK).mem_nhds hs)
  obtain ⟨q, hq₀, hqs⟩ := exists_rat_btwn hlu.1
  have hq : (q : ℝ) ∈ J := hsub ⟨hq₀,hqs.trans hlu.2⟩
  have hd : 0 < s-(q : ℝ) := sub_pos.mpr hqs
  have he : affineField (affineField A P q) P (s-q) = affineField A P s := by
    rw [affineField_translate, add_sub_cancel]
  refine mem_iUnion.mpr ⟨q,?_⟩
  simp only [B,hq,ite_true]
  exact ⟨s-(q : ℝ), ⟨hd,E,he.symm ▸ h₀,he.symm ▸ h₁⟩, by ring⟩

/-- Disjoint compact momentum windows yield countably many flat-band exceptions. -/
theorem constantAdjustment_flat_parameters_countable (A : Field) (hA : BoundedField A)
    (hAs : ∀ x i j, A x i j = A x j i) (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (hPSD : RealElliptic (constantTensor K hK).field 0) (k₀ k₁ : Phase)
    (hgap : ∀ M > 0, ∃ δ > 0, ∀ E ∈ Icc 0 M,
      eitherSpectralGap (range (constantModeEnergy K k₀)) (range (constantModeEnergy K k₁)) E δ) :
    {s ∈ constantAdjustmentDomain A K hK |
      ¬ NoFlatOn (affineField A (constantTensor K hK).field s) univ}.Countable := by
  apply (constantAdjustment_collisions_countable A hA hAs K hK hPSD k₀ k₁ hgap).mono
  rintro s ⟨hs,hbad⟩
  refine ⟨hs,?_⟩
  by_contra hno
  exact hbad (SeparatedFibres.noFlatOn (fun E hE => hno ⟨E,hE⟩))

/-- An integer factor with nonzero image and coercive quotient supplies
the compact momentum gaps in any open region of comparison phases. -/
theorem integerFactorAdjustment_flat_parameters_countable {ι : Type*} [Fintype ι]
    (A : Field) (hA : BoundedField A) (hAs : ∀ x i j, A x i j = A x j i)
    (K : Fin 3 → Fin 3 → ℝ) (hK : ∀ i j, K i j = K j i)
    (L : ι → Fin 3 → ℤ) (hL : ∃ i j,L i j ≠ 0) (H : (ι → ℝ) → ℝ)
    (hfac : ∀ v : Phase, (∑ i,∑ j,K i j*(v i*v j)) = H (fun i => ∑ j,(L i j:ℝ)*v j))
    (a : ℝ) (ha : 0 < a) (hH : ∀ v, a * ∑ i,v i^2 ≤ H v) :
    {s ∈ constantAdjustmentDomain A K hK |
      ¬ NoFlatOn (affineField A (constantTensor K hK).field s) univ}.Countable := by
  obtain ⟨k₁,_,hg⟩ := nonzero_integerFactor_compact_gaps K L hL H hfac a ha hH 0 univ
    isOpen_univ univ_nonempty
  have hPSD : RealElliptic (constantTensor K hK).field 0 := by
    intro x v
    simp only [constantTensor_field, zero_mul]
    rw [hfac]
    exact (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hH _)
  exact constantAdjustment_flat_parameters_countable A hA hAs K hK hPSD 0 k₁
    (fun M _ => hg (Icc 0 M) isCompact_Icc)

end PeriodicAcoustic
