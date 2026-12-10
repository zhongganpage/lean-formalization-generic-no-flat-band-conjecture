import PeriodicAcoustic.Class65MiddleCachedAnnulus

/-! A 210-label candidate rectangle suffices for the first literal
inertia interval, whose phase has second component one half. -/

namespace PeriodicAcoustic.Class65

open Class63 MiddleWindowRow

def firstMiddleInertiaRow : MiddleWindowRow := ⟨1238,1298,4,6⟩

theorem firstMiddleInertiaRow_mem : firstMiddleInertiaRow ∈ middleWindowRows := by
  have h : middleWindowRows.head? = some firstMiddleInertiaRow := rfl
  cases hList : middleWindowRows with
  | nil => simp only [hList,List.head?_nil,reduceCtorEq] at h
  | cons r rows =>
    have hr : r = firstMiddleInertiaRow := Option.some.inj (by simpa only [hList,List.head?_cons] using h)
    exact List.mem_cons.mpr (Or.inl hr.symm)

private def firstAnnulusCandidateAxis (n : ℕ) : Finset ℤ :=
  (Finset.range n).image (fun k : ℕ => (k : ℤ)-7)

def firstAnnulusCandidateBox : Finset TransverseIndex :=
  ((firstAnnulusCandidateAxis 15).product (firstAnnulusCandidateAxis 14)).image (fun p => ![p.1,p.2])

private theorem mem_firstAnnulusCandidateAxis (n : ℕ) (k : ℤ) (hlo : -7 ≤ k) (hhi : k+7 < n) :
    k ∈ firstAnnulusCandidateAxis n := by
  let a := (k+7).toNat
  have ha : (a : ℤ) = k+7 := Int.toNat_of_nonneg (by omega)
  have ha' : a < n := by omega
  exact Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha',by omega⟩

theorem mem_firstAnnulusCandidateBox_of_coarse (m : TransverseIndex)
    (hCoarse : firstMiddleInertiaRow.detuningNumerator m ≤ 37*12800) :
    m ∈ firstAnnulusCandidateBox := by
  have hNear := le_abs_self (200*firstMiddleInertiaRow.kineticNumerator m-
    firstMiddleInertiaRow.midpointNumerator)
  have hBound : firstMiddleInertiaRow.kineticNumerator m < 57^2 := by
    change |200*firstMiddleInertiaRow.kineticNumerator m-162304|-3840 ≤ 473600 at hCoarse
    change 200*firstMiddleInertiaRow.kineticNumerator m-162304 ≤
      |200*firstMiddleInertiaRow.kineticNumerator m-162304| at hNear
    norm_num at ⊢
    omega
  change (8*m 0+0)^2+(8*m 1+4)^2 < 57^2 at hBound
  have h₀ : (8*m 0)^2 < 57^2 := by
    have h := (le_add_of_nonneg_right (sq_nonneg (8*m 1+4))).trans_lt hBound
    simpa only [add_zero] using h
  have h₁ : (8*m 1+4)^2 < 57^2 := (le_add_of_nonneg_left (sq_nonneg (8*m 0+0))).trans_lt hBound
  have hAbs₀ : |8*m 0| < 57 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 57)).mp
    rwa [sq_abs]
  have hAbs₁ : |8*m 1+4| < 57 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 57)).mp
    rwa [sq_abs]
  obtain ⟨h₀l,h₀r⟩ := abs_lt.mp hAbs₀
  obtain ⟨h₁l,h₁r⟩ := abs_lt.mp hAbs₁
  refine Finset.mem_image.mpr ⟨(m 0,m 1),Finset.mem_product.mpr
    ⟨mem_firstAnnulusCandidateAxis 15 (m 0) (by omega) (by omega),
      mem_firstAnnulusCandidateAxis 14 (m 1) (by omega) (by omega)⟩,?_⟩
  funext j
  fin_cases j <;> rfl

def firstCachedAnnulusCore : Finset TransverseIndex :=
  firstAnnulusCandidateBox.filter (fun m =>
    firstMiddleInertiaRow.detuningNumerator m ≤ 37*12800 ∧ firstMiddleInertiaRow.cachedAnnulusKeep m)

set_option maxRecDepth 4096 in
theorem firstCachedAnnulusCore_eq : firstCachedAnnulusCore = firstMiddleInertiaRow.literalMiddleAnnulusCore := by
  rw [← firstMiddleInertiaRow.cachedAnnulusCore_eq]
  ext m
  rw [firstCachedAnnulusCore,cachedAnnulusCore,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨_,hNear,hKeep⟩
    have hU : firstMiddleInertiaRow.upperHundredths ≤ 1264102 := by decide +kernel
    have hPhase : 0 ≤ firstMiddleInertiaRow.phaseCode ∧ firstMiddleInertiaRow.phaseCode < 64 := by decide +kernel
    exact ⟨firstMiddleInertiaRow.mem_middleCandidateBox_of_coarseAnnulus m hU hPhase hNear,hNear,hKeep⟩
  · rintro ⟨_,hNear,hKeep⟩
    exact ⟨mem_firstAnnulusCandidateBox_of_coarse m hNear,hNear,hKeep⟩

end PeriodicAcoustic.Class65
