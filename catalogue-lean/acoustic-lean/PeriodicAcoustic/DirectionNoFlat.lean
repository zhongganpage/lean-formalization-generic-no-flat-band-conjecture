import PeriodicAcoustic.ComplexFourierRows
import PeriodicAcoustic.DirectionEnergy
import PeriodicAcoustic.DirectionProjection
import PeriodicAcoustic.IntegralDirection
import PeriodicAcoustic.LocalZeros
import PeriodicAcoustic.RealFlatness
import PeriodicAcoustic.SectorPencil

/-! A nonzero integer direction annihilating the Fourier support excludes
flat bands at every energy. The proof does not need a lattice coordinate change. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic

/-- All effective frequencies have zero pairing with the chosen direction. -/
def TrigTensor.DirectionSupport (A : TrigTensor) (d : Index) : Prop :=
  ∀ g, modeMark d g ≠ 0 → ∀ i j, A.coefficient g i j = 0

theorem TrigTensor.directionSupport_of_frequencies (A : TrigTensor) (d : Index)
    (hd : ∀ g ∈ A.frequencies, modeMark d g = 0) : A.DirectionSupport d := by
  intro g hg i j
  have hz : g ≠ 0 := by
    rintro rfl
    exact hg (by simp [modeMark])
  have hp : g ∉ A.frequencies := fun h => hg (hd g h)
  have hn : -g ∉ A.frequencies := by
    intro h
    have ht := hd (-g) h
    rw [modeMark_neg] at ht
    exact hg (neg_eq_zero.mp ht)
  exact A.coefficient_eq_zero_of_outside g i j hz hp hn

private theorem TrigTensor.complexEntry_zero_between_directions (A : TrigTensor) (d : Index)
    (hA : A.DirectionSupport d) (z : Fin 3 → ℂ) {n m : Index}
    (hnm : modeMark d n ≠ modeMark d m) : A.complexBlochEntry z n m = 0 := by
  have h := hA (n-m) (by rwa [modeMark_sub, sub_ne_zero])
  simp [TrigTensor.complexBlochEntry, h]

private theorem TrigTensor.exists_direction_kernel (A : TrigTensor) (d : Index)
    (hA : A.DirectionSupport d) (E : ℝ) (z : Fin 3 → ℂ)
    (u : formGraph 0) (hu : u ≠ 0) (hker : complexFormPencil A.field A.boundedField E z u = 0) :
    ∃ (r : ℤ) (v : formGraph 0), v ≠ 0 ∧ directionProjection d r v = v ∧
      complexFormPencil A.field A.boundedField E z v = 0 := by
  obtain ⟨r, hr⟩ := exists_directionProjection_value_ne_zero 0 d u hu
  refine ⟨r, directionProjection d r u, fun hz => hr (by rw [hz, map_zero]),
    directionProjection_idempotent 0 d r u, ?_⟩
  apply (A.complexFormPencil_kernel_iff_rows E z _).mpr
  intro n
  simp only [directionProjection_value_coeff]
  have hterm (m : Index) :
      A.complexBlochEntry z n m *
          (if modeMark d m = r then mFourierCoeff (formGraphValue 0 u) m else 0) =
        if modeMark d n = r then A.complexBlochEntry z n m *
          mFourierCoeff (formGraphValue 0 u) m else 0 := by
    by_cases h : modeMark d n = modeMark d m
    · rw [h]
      split_ifs <;> simp
    · simp [A.complexEntry_zero_between_directions d hA z h]
  simp_rw [hterm]
  by_cases h : modeMark d n = r
  · simpa only [ite_eq_left h] using A.complexFourierRow_of_kernel E z u hker n
  · simp [h]

private def directionLine (d : Index) (q : Phase) (t : ℂ) : Fin 3 → ℂ :=
  fun j => (q j : ℂ) + t * (d j : ℂ)

private theorem analyticAt_directionLine (d : Index) (q : Phase) (t : ℂ) :
    AnalyticAt ℂ (directionLine d q) t := by
  apply AnalyticAt.pi
  intro j
  exact analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

private def diagonalDirectionPencil (A : TrigTensor) (E : ℝ) (d : Index) (r : ℤ)
    (z : Fin 3 → ℂ) : formGraph 0 →L[ℂ] formGraph 0 :=
  projectedOperator (directionProjection d r) (complexFormPencil A.field A.boundedField E z)

private def directionLocus (A : TrigTensor) (E : ℝ) (d : Index) (q : Phase) (r : ℤ) : Set ℂ :=
  {t | ∃ u : formGraph 0, u ≠ 0 ∧ diagonalDirectionPencil A E d r (directionLine d q t) u = 0}

private theorem directionProjection_preserves_exterior (d : Index) (r : ℤ) (S : Finset Index)
    (u : exteriorGraph 0 S) : directionProjection d r u.1 ∈ exteriorGraph 0 S := by
  apply (mem_exteriorGraph 0 S _).mpr
  intro n hn
  change mFourierCoeff (formGraphValue 0 (directionProjection d r u.1)) n = 0
  rw [directionProjection_value_coeff]
  split
  · exact (mem_exteriorGraph 0 S _).mp u.2 n hn
  · rfl

private theorem directionLocus_omission (A : TrigTensor) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A.field a) (E : ℝ) (d : Index) (hd : d ≠ 0) (q : Phase) (r : ℤ) :
    ∃ t : ℂ, t ∉ directionLocus A E d q r := by
  obtain ⟨t, ht⟩ := exists_positive_direction_slice_at_offset A.field A.boundedField a ha hell d hd r E q
  refine ⟨(t : ℂ), ?_⟩
  rintro ⟨u, hu, hp⟩
  let Q := directionProjection d r
  let T := complexFormPencil A.field A.boundedField E (directionLine d q (t : ℂ))
  have hi := directionProjection_idempotent 0 d r
  have hqu := projection_eq_self_of_projectedOperator_kernel Q T u hi hp
  have hs := directionProjection_support_of_fixed 0 d r u hqu
  have hpos : 0 < (inner ℂ u (T u)).re := ht u hu hs
  have hpair := projectedOperator_pairing Q T (directionProjection_inner 0 d r) hi u
  change projectedOperator Q T u = 0 at hp
  rw [hp, inner_zero_right, Complex.zero_re, hqu, sub_self, norm_zero, zero_pow (by decide), add_zero]
    at hpair
  exact (ne_of_gt hpos) hpair.symm

/-- At each prescribed energy, every real line parallel to an invariant
integer direction has at most countably many exceptional phases. -/
theorem TrigTensor.direction_present_countable_at_offset (A : TrigTensor) (d : Index) (hd : d ≠ 0)
    (hA : A.DirectionSupport d) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a)
    (E : ℝ) (q : Phase) :
    {t : ℝ | Present A.field (fun j => q j + t * (d j : ℝ)) E}.Countable := by
  have htests (r : ℤ) : HasLocalHolomorphicTests (directionLocus A E d q r) :=
    (projectedPencil_hasLocalHolomorphicTests A.field A.boundedField a ha hell E
      (directionProjection d r) (directionProjection_inner 0 d r)
      (directionProjection_idempotent 0 d r) (directionProjection_preserves_exterior d r)).preimage_line
        (directionLine d q) (analyticAt_directionLine d q)
  apply (countable_real_union_of_omitted_sectors (directionLocus A E d q) htests
    (directionLocus_omission A a ha hell E d hd q)).mono
  intro t ht
  let k : Phase := fun j => q j + t * (d j : ℝ)
  have hk : (fun j => (k j : ℂ)) = directionLine d q (t : ℂ) := by funext j; simp [k, directionLine]
  have hcomplex := (complexPresent_real_iff A.field A.boundedField E k).mpr ht
  rw [hk] at hcomplex
  obtain ⟨u, hu, hp⟩ := hcomplex
  obtain ⟨r, v, hv, hs, he⟩ := A.exists_direction_kernel d hA E (directionLine d q (t : ℂ)) u hu hp
  exact ⟨r, v, hv, projectedOperator_of_kernel _ _ v hs he⟩

theorem TrigTensor.direction_present_countable (A : TrigTensor) (d : Index) (hd : d ≠ 0)
    (hA : A.DirectionSupport d) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) (E : ℝ) :
    {t : ℝ | Present A.field (fun j => t * (d j : ℝ)) E}.Countable := by
  simpa using A.direction_present_countable_at_offset d hd hA a ha hell E 0

theorem TrigTensor.noFlatOn_univ_of_directionSupport (A : TrigTensor) (d : Index) (hd : d ≠ 0)
    (hA : A.DirectionSupport d) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) :
    NoFlatOn A.field Set.univ := by
  intro E _
  obtain ⟨t, ht⟩ := ((A.direction_present_countable d hd hA a ha hell E).dense_compl ℝ).nonempty
  exact ⟨fun j => t * (d j : ℝ), ht⟩

/-- The actual Fourier support after coincident signed contributions have
been added together. A recorded zero coefficient contributes no direction. -/
def TrigTensor.effectiveFrequencies (A : TrigTensor) : Finset Index := by
  classical
  exact (A.outgoing 0).filter fun g => ∃ i j, A.coefficient g i j ≠ 0

theorem TrigTensor.mem_effectiveFrequencies (A : TrigTensor) (g : Index) :
    g ∈ A.effectiveFrequencies ↔ ∃ i j, A.coefficient g i j ≠ 0 := by
  classical
  unfold TrigTensor.effectiveFrequencies
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨i, j, hne⟩ := h
  by_contra hout
  apply hne
  apply A.coefficient_eq_zero_of_outside g i j
  · rintro rfl
    exact hout (Finset.mem_insert_self _ _)
  · intro hg
    apply hout
    simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image, add_zero]
    exact Or.inr (Or.inl ⟨g, hg, rfl⟩)
  · intro hg
    apply hout
    simp only [TrigTensor.outgoing, Finset.mem_insert, Finset.mem_union, Finset.mem_image, add_zero]
    exact Or.inr (Or.inr ⟨-g, hg, neg_neg _⟩)

/-- Class 02. If the real span of the effective Fourier support has
dimension at most two, then the tensor has no flat energy. -/
theorem TrigTensor.noFlatOn_univ_of_low_frequency_rank (A : TrigTensor)
    (hrank : Module.finrank ℝ (realFrequencySpan A.effectiveFrequencies) ≤ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) :
    NoFlatOn A.field Set.univ := by
  obtain ⟨d, hd, hdS⟩ := exists_integer_normal_of_finrank_le_two A.effectiveFrequencies hrank
  apply A.noFlatOn_univ_of_directionSupport d hd _ a ha hell
  intro g hg i j
  by_contra hne
  exact hg (hdS g ((A.mem_effectiveFrequencies g).mpr ⟨i, j, hne⟩))

theorem TrigTensor.low_frequency_rank_omitted_in_open (A : TrigTensor)
    (hrank : Module.finrank ℝ (realFrequencySpan A.effectiveFrequencies) ≤ 2)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) (E : ℝ)
    (U : Set Phase) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ k ∈ U, ¬ Present A.field k E :=
  dense_iff_inter_open.mp (dense_phases_omitting A.field A.boundedField a ha hell E
    (A.noFlatOn_univ_of_low_frequency_rank hrank a ha hell E (Set.mem_univ _))) U hU hne

end PeriodicAcoustic
