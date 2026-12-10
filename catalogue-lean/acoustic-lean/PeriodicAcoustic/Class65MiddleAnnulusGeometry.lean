import PeriodicAcoustic.Class65MiddleAnnulusRows
import PeriodicAcoustic.Class65MiddleWindowData

/-! A single finite lattice box covers the source's annulus for every
middle-window row. Filtering by the exact row predicate selects the core. -/

namespace PeriodicAcoustic.Class65

open Class63

private theorem chain_bounds (rows : List MiddleWindowRow)
    (start finish : ℕ) (h : middleChainEnd start rows = some finish) :
    start ≤ finish ∧ ∀ r ∈ rows, r.upperHundredths ≤ finish := by
  induction rows generalizing start with
  | nil =>
    have hEq : start = finish := Option.some.inj h
    subst finish
    simp
  | cons a rows ih =>
    simp only [middleChainEnd] at h
    split at h
    · rename_i hNext
      obtain ⟨hA,hRows⟩ := ih a.upperHundredths h
      refine ⟨hNext.2.le.trans hA,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with hEq|hr
      · simpa only [hEq] using hA
      · exact hRows r hr
    · contradiction

theorem upperHundredths_le_of_mem_middleWindow (r : MiddleWindowRow) (hr : r ∈ middleWindowRows) :
    r.upperHundredths ≤ 1264102 :=
  (chain_bounds middleWindowRows 1238 1264102 middleWindowRows_chainEnd).2 r hr

namespace MiddleWindowRow

set_option maxRecDepth 4000

theorem phaseEighths_le_seven (r : MiddleWindowRow) (hCode : 0 ≤ r.phaseCode ∧ r.phaseCode < 64) :
    r.phaseEighths.1 ≤ 7 ∧ r.phaseEighths.2 ≤ 7 := by
  obtain ⟨hLo,hHi⟩ := hCode
  have hCast : (r.phaseCode.toNat : ℤ) = r.phaseCode := Int.toNat_of_nonneg hLo
  change r.phaseCode.toNat/8 ≤ 7 ∧ r.phaseCode.toNat%8 ≤ 7
  omega

def middleCandidateAxis : Finset ℤ :=
  (Finset.range 226).image (fun k : ℕ => (k : ℤ)-113)

def middleCandidateBox : Finset TransverseIndex :=
  (middleCandidateAxis.product middleCandidateAxis).image (fun p => ![p.1,p.2])

private theorem mem_middleCandidateAxis (k : ℤ) (hLo : -113 ≤ k) (hHi : k ≤ 112) :
    k ∈ middleCandidateAxis := by
  let a := (k+113).toNat
  have hA : (a : ℤ) = k+113 := Int.toNat_of_nonneg (by omega)
  have hNum : (a : ℤ) < 226 := by omega
  have hMem : a ∈ Finset.range 226 := Finset.mem_range.mpr (by exact_mod_cast hNum)
  exact Finset.mem_image.mpr ⟨a,hMem,by omega⟩

theorem mem_middleCandidateBox_of_coarseAnnulus (r : MiddleWindowRow) (m : TransverseIndex)
    (hUpper : r.upperHundredths ≤ 1264102)
    (hCode : 0 ≤ r.phaseCode ∧ r.phaseCode < 64)
    (hAnnulus : r.detuningNumerator m ≤ 37*12800) :
    m ∈ middleCandidateBox := by
  have hB := r.phaseEighths_le_seven hCode
  have hK := le_abs_self (200*r.kineticNumerator m-r.midpointNumerator)
  have hEnergy : 200*r.kineticNumerator m ≤ 128*(r.upperHundredths : ℤ)+37*12800 := by
    unfold detuningNumerator midpointNumerator radiusNumerator at hAnnulus
    unfold midpointNumerator at hK
    omega
  have hMax : r.kineticNumerator m < 904^2 := by
    norm_num at hEnergy ⊢
    omega
  have h0 : (8*m 0+(r.phaseEighths.1 : ℤ))^2 < 904^2 := by
    unfold kineticNumerator at hMax
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt hMax
  have h1 : (8*m 1+(r.phaseEighths.2 : ℤ))^2 < 904^2 := by
    unfold kineticNumerator at hMax
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt hMax
  have chop (k : ℤ) (b : ℕ) (hb : b ≤ 7) (hk : (8*k+(b : ℤ))^2 < 904^2) :
      -113 ≤ k ∧ k ≤ 112 := by
    have ha : |8*k+(b : ℤ)| < 904 := by
      apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 904)).mp
      rwa [sq_abs]
    obtain ⟨hl,hu⟩ := abs_lt.mp ha
    omega
  obtain ⟨ha0,ha1⟩ := chop (m 0) r.phaseEighths.1 hB.1 h0
  obtain ⟨hb0,hb1⟩ := chop (m 1) r.phaseEighths.2 hB.2 h1
  refine Finset.mem_image.mpr ⟨(m 0,m 1),Finset.mem_product.mpr
    ⟨mem_middleCandidateAxis _ ha0 ha1,mem_middleCandidateAxis _ hb0 hb1⟩,?_⟩
  funext j
  fin_cases j <;> rfl

theorem coarseAnnulus_of_annulusKeep (r : MiddleWindowRow) (m : TransverseIndex)
    (hPad : r.pad ≤ 23) (hRho : ∀ i, r.exteriorRho ∅ m i ≤ 14)
    (hKeep : r.annulusKeep m) : r.detuningNumerator m ≤ 37*12800 := by
  rcases hKeep with hz|⟨i,hi⟩
  · exact hz.trans (by norm_num)
  · have hs : (r.pad : ℚ) ≤ 23 := by exact_mod_cast hPad
    have h : (r.detuningNumerator m : ℚ) ≤ (37*12800 : ℚ) := by
      unfold exteriorWeight at hi
      linarith only [hi,hs,hRho i]
    exact_mod_cast h

private instance (r : MiddleWindowRow) (m : TransverseIndex) : Decidable (r.annulusKeep m) := by
  unfold annulusKeep
  infer_instance

def literalMiddleAnnulusCore (r : MiddleWindowRow) : Finset TransverseIndex :=
  middleCandidateBox.filter (fun m => r.detuningNumerator m ≤ 37*12800 ∧ r.annulusKeep m)

theorem mem_literalMiddleAnnulusCore (r : MiddleWindowRow) (m : TransverseIndex)
    (hUpper : r.upperHundredths ≤ 1264102) (hCode : 0 ≤ r.phaseCode ∧ r.phaseCode < 64)
    (hPad : r.pad ≤ 23) (hRho : ∀ i, r.exteriorRho ∅ m i ≤ 14) :
    m ∈ r.literalMiddleAnnulusCore ↔ r.annulusKeep m := by
  classical
  rw [literalMiddleAnnulusCore,Finset.mem_filter]
  refine ⟨fun h => h.2.2,fun hm => ?_⟩
  have hCoarse := r.coarseAnnulus_of_annulusKeep m hPad hRho hm
  exact ⟨r.mem_middleCandidateBox_of_coarseAnnulus m hUpper hCode hCoarse,hCoarse,hm⟩

end MiddleWindowRow
end PeriodicAcoustic.Class65
