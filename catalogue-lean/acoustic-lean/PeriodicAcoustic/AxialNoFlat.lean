import PeriodicAcoustic.AxialEnergy
import PeriodicAcoustic.AxialKernel
import PeriodicAcoustic.LocalZeros
import PeriodicAcoustic.SectorPencil

/-! All-energy omission when the material's Fourier support is perpendicular
to the first coordinate. Mixed tensor entries are allowed. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace PeriodicAcoustic

private def axialLine (t : ℂ) : Fin 3 → ℂ := fun j => if j = 0 then t else 0

private theorem analyticAt_axialLine (t : ℂ) : AnalyticAt ℂ axialLine t := by
  apply AnalyticAt.pi
  intro j
  by_cases hj : j = 0
  · simp only [axialLine, ite_eq_left hj]
    change AnalyticAt ℂ (id : ℂ → ℂ) t
    exact analyticAt_id
  · simpa only [axialLine, ite_eq_right hj] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) t)

private def sectorLocus (A : TrigTensor) (E : ℝ) (r : ℤ) : Set ℂ :=
  {t | ∃ u : formGraph 0, u ≠ 0 ∧ sectorPencil A.field A.boundedField E r (axialLine t) u = 0}

private theorem sectorLocus_omission (A : TrigTensor) (a : ℝ) (ha : 0 < a)
    (hell : RealElliptic A.field a) (E : ℝ) (r : ℤ) :
    ∃ t : ℂ, t ∉ sectorLocus A E r := by
  obtain ⟨t, ht⟩ := exists_positive_axial_slice A.field A.boundedField a ha hell r E
  refine ⟨(t : ℂ), ?_⟩
  rintro ⟨u, hu, hp⟩
  have hax := axial_of_sectorPencil_kernel A.field A.boundedField E r _ u hp
  have hpos := ht u hu hax
  change 0 < (inner ℂ u (complexFormPencil A.field A.boundedField E (axialLine t) u)).re at hpos
  have hpair := sectorPencil_pairing A.field A.boundedField E r (axialLine t) u
  rw [hp, inner_zero_right, Complex.zero_re, hax, sub_self, norm_zero, zero_pow (by decide), add_zero]
    at hpair
  exact (ne_of_gt hpos) hpair.symm

/-- At a fixed energy, at most countably many first-coordinate phases on
the line through zero can support a weak eigenfunction. -/
theorem TrigTensor.axial_present_countable (A : TrigTensor) (hA : A.AxialFourierSupport)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) (E : ℝ) :
    {t : ℝ | Present A.field (fun j => if j = 0 then t else 0) E}.Countable := by
  have htests (r : ℤ) : HasLocalHolomorphicTests (sectorLocus A E r) :=
    (sectorPencil_hasLocalHolomorphicTests A.field A.boundedField a ha hell E r).preimage_line
      axialLine analyticAt_axialLine
  apply (countable_real_union_of_omitted_sectors (sectorLocus A E) htests
    (sectorLocus_omission A a ha hell E)).mono
  intro t ht
  let k : Phase := fun j => if j = 0 then t else 0
  have hk : (fun j => (k j : ℂ)) = axialLine (t : ℂ) := by
    funext j
    unfold k axialLine
    split <;> simp
  have hcomplex := (complexPresent_real_iff A.field A.boundedField E k).mpr ht
  rw [hk] at hcomplex
  obtain ⟨u, hu, hp⟩ := hcomplex
  obtain ⟨r, v, hv, hs, he⟩ := A.exists_axial_kernel hA E (axialLine (t : ℂ)) u hu hp
  exact ⟨r, v, hv, sectorPencil_of_axial_kernel A.field A.boundedField E r _ v hs he⟩

/-- No flat energy for any positive elliptic tensor whose coefficients
are independent of the first coordinate in its finite Fourier expansion. -/
theorem TrigTensor.noFlatOn_univ_of_axialFourierSupport (A : TrigTensor) (hA : A.AxialFourierSupport)
    (a : ℝ) (ha : 0 < a) (hell : RealElliptic A.field a) :
    NoFlatOn A.field Set.univ := by
  intro E _
  obtain ⟨t, ht⟩ := ((A.axial_present_countable hA a ha hell E).dense_compl ℝ).nonempty
  exact ⟨fun j => if j = 0 then t else 0, ht⟩

end PeriodicAcoustic
