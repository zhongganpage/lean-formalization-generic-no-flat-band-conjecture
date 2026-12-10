import PeriodicAcoustic.Class56ShellContacts
import PeriodicAcoustic.Class56LiteralHarmonics
import PeriodicAcoustic.Class38FiniteConstantBridge

/-! Removing the restored transverse mean leaves exactly the allowed
transverse shifts on all nonzero axial lags. -/

noncomputable section

open Set MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate

namespace PeriodicAcoustic.Class56

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Both orientations of the five possible crossing displacements. -/
def signedContactShifts : Finset TransverseIndex := contactShifts ∪ contactShifts.image Neg.neg

theorem neg_mem_signedContactShifts_iff (q : TransverseIndex) :
    -q ∈ signedContactShifts ↔ q ∈ signedContactShifts := by
  have h (x : TransverseIndex) : x ∈ signedContactShifts ↔ x ∈ contactShifts ∨ -x ∈ contactShifts := by
    simp only [signedContactShifts,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (hx|⟨y,hy,hxy⟩)
      · exact Or.inl hx
      · exact Or.inr (by simpa only [← hxy,neg_neg] using hy)
    · rintro (hx|hx)
      · exact Or.inl hx
      · exact Or.inr ⟨-x,hx,neg_neg x⟩
  rw [h,h,neg_neg,or_comm]

/-- Contact avoidance in either direction at the same real phase. -/
theorem signedContacts_avoid_of_contacts_avoid {e : ℝ} {β : TransversePhase}
    (h : ∀ q ∈ contactShifts, ∀ m : TransverseIndex,
      m ∈ freeTransverseShell 1 1 e shellHalfWidth β →
        m+q ∉ freeTransverseShell 1 1 e shellHalfWidth β) :
    ∀ q ∈ signedContactShifts, ∀ m : TransverseIndex,
      m ∈ freeTransverseShell 1 1 e shellHalfWidth β →
        m+q ∉ freeTransverseShell 1 1 e shellHalfWidth β := by
  intro q hq m hm hmq
  rcases Finset.mem_union.mp hq with hq|hq
  · exact h q hq m hm hmq
  · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have hp : m+-r+r = m := by abel
    exact h r hr (m+-r) hmq (hp.symm ▸ hm)

/-- The first harmonic after restoring its transverse constant. -/
def correctedFirstAxialHarmonic (y : TransverseCell) : ℂ :=
  firstAxialHarmonic y+3/40

/-- The field used in the finite off-diagonal bridge after restoring
the constant first-harmonic links. -/
def crossingProfile : Cell → ℝ :=
  Class48.twoHarmonicProfile axialAverage correctedFirstAxialHarmonic secondAxialHarmonic

private theorem integral_transverse_character (n : TransverseIndex) :
    (∫ y : TransverseCell, mFourier n y) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 n
  simpa only [ContinuousMap.inner_toLp,mFourierLp,← mFourier_neg,neg_zero,mFourier_zero,
    ContinuousMap.one_apply,map_one,mul_one,one_mul,eq_comm] using h

private theorem mFourierCoeff_scaled_character (z : ℂ) (a q : TransverseIndex) :
    mFourierCoeff (fun y : TransverseCell => z*mFourier a y) q = if a = q then z else 0 := by
  unfold mFourierCoeff
  simp only [smul_eq_mul]
  simp_rw [mul_left_comm (mFourier (-q) _) z,← mFourier_add]
  rw [integral_const_mul,integral_transverse_character]
  by_cases h : a = q
  · subst a
    simp
  · have hn : -q+a ≠ 0 := by
      intro he
      apply h
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using he)
    simp [h,hn]

private theorem mFourierCoeff_conj_profile (f : TransverseCell → ℂ) (q : TransverseIndex) :
    mFourierCoeff (fun y => conj (f y)) q = conj (mFourierCoeff f (-q)) := by
  unfold mFourierCoeff
  simp only [smul_eq_mul,neg_neg,← integral_conj,map_mul,← mFourier_neg]

theorem correctedFirstAxialHarmonic_eq_fourier (y : TransverseCell) :
    correctedFirstAxialHarmonic y = ∑ j ∈ (Finset.univ.erase (1:Fin 6)),
      (firstAxialHarmonicTerms j).2*mFourier (firstAxialHarmonicTerms j).1 y := by
  rw [correctedFirstAxialHarmonic,firstAxialHarmonic_eq_finite_fourier]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin 6))
    (fun j => (firstAxialHarmonicTerms j).2*mFourier (firstAxialHarmonicTerms j).1 y)
      (Finset.mem_univ (1:Fin 6))
  have hTerm : (firstAxialHarmonicTerms 1).2*mFourier (firstAxialHarmonicTerms 1).1 y =
      (-3/40:ℂ) := by
    have h0 : (firstAxialHarmonicTerms 1).1 = 0 := by decide +kernel
    rw [h0,mFourier_zero,ContinuousMap.one_apply,mul_one]
    rfl
  rw [hTerm] at h
  rw [← h]
  ring

private theorem first_nonzero_terms_mem_contactShifts (j : Fin 6) (hj : j ≠ 1) :
    (firstAxialHarmonicTerms j).1 ∈ contactShifts := by
  fin_cases j <;> first | contradiction | decide +kernel

theorem correctedFirstAxialHarmonic_coeff_zero_of_not_mem (q : TransverseIndex)
    (hq : q ∉ signedContactShifts) : mFourierCoeff correctedFirstAxialHarmonic q = 0 := by
  have hInt (j : Fin 6) : Integrable (fun y : TransverseCell =>
      mFourier (-q) y*((firstAxialHarmonicTerms j).2*mFourier (firstAxialHarmonicTerms j).1 y)) :=
    ((mFourier (-q)).continuous.mul ((mFourier (firstAxialHarmonicTerms j).1).continuous.const_mul
      (firstAxialHarmonicTerms j).2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : mFourierCoeff correctedFirstAxialHarmonic q =
      ∑ j ∈ (Finset.univ.erase (1:Fin 6)), mFourierCoeff (fun y : TransverseCell =>
        (firstAxialHarmonicTerms j).2*mFourier (firstAxialHarmonicTerms j).1 y) q := by
    unfold mFourierCoeff
    simp_rw [smul_eq_mul,correctedFirstAxialHarmonic_eq_fourier,Finset.mul_sum]
    exact integral_finsetSum _ (fun j _ => hInt j)
  rw [hsum]
  apply Finset.sum_eq_zero
  intro j hj
  have hne : (firstAxialHarmonicTerms j).1 ≠ q := by
    intro he
    apply hq
    exact Finset.mem_union.mpr (Or.inl (he ▸ first_nonzero_terms_mem_contactShifts j
      (Finset.mem_erase.mp hj).1))
  rw [mFourierCoeff_scaled_character,ite_eq_right hne]

theorem secondAxialHarmonic_coeff_zero_of_not_mem (q : TransverseIndex)
    (hq : q ∉ signedContactShifts) : mFourierCoeff secondAxialHarmonic q = 0 := by
  let a : TransverseIndex := ![0,1]
  have ha (y : TransverseCell) : mFourier a y = fourier 1 (y 1) := by
    simp [a,mFourier,Fin.prod_univ_two,fourier_apply]
  have hne : a ≠ q := by
    intro h
    apply hq
    exact Finset.mem_union.mpr (Or.inl (h ▸ Finset.mem_image.mpr
      ⟨(4:Fin 5),Finset.mem_univ _,rfl⟩))
  have he : secondAxialHarmonic = fun y => (49/100:ℂ)*mFourier a y := by
    funext y
    simp [secondAxialHarmonic,ha y]
  rw [he,mFourierCoeff_scaled_character,ite_eq_right hne]

/-- No nonzero axial lag of the crossing profile contains a transverse
coefficient outside the signed five-shift set, including zero. -/
theorem crossingProfile_coeff_zero_of_not_mem (n : ℤ) (hn : n ≠ 0) (q : TransverseIndex)
    (hq : q ∉ signedContactShifts) :
    mFourierCoeff (fun y => axialSliceFourierCoeff crossingProfile y n) q = 0 := by
  have hq' : -q ∉ signedContactShifts := fun hh => hq ((neg_mem_signedContactShifts_iff q).mp hh)
  unfold crossingProfile
  simp_rw [Class48.axialSliceFourierCoeff_twoHarmonicProfile]
  by_cases h₁ : n = 1
  · simp [h₁,correctedFirstAxialHarmonic_coeff_zero_of_not_mem _ hq]
  by_cases h₂ : n = -1
  · simp [h₂,mFourierCoeff_conj_profile,correctedFirstAxialHarmonic_coeff_zero_of_not_mem _ hq']
  by_cases h₃ : n = 2
  · simp [h₃,secondAxialHarmonic_coeff_zero_of_not_mem _ hq]
  by_cases h₄ : n = -2
  · simp [h₄,mFourierCoeff_conj_profile,secondAxialHarmonic_coeff_zero_of_not_mem _ hq']
  simp [hn,h₁,h₂,h₃,h₄,mFourierCoeff]

end PeriodicAcoustic.Class56
