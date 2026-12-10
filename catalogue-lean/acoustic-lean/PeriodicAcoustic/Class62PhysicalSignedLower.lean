import PeriodicAcoustic.Class62FiniteSignedComparison
import PeriodicAcoustic.Class62SecondCenterPhysical
import PeriodicAcoustic.Class59ReflectedSupport

/-! The literal Class 62 diagonal bound on the full physical graph,
after subtracting the four second-harmonic center links. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class62

open Class37 Class59

attribute [local instance] circleHaarMeasureSpace

def signedCoreLabels : Finset ℤ := Finset.Icc (-5) 4

def signedCorePhysical (f : CellL2) : ℝ :=
  ∑ n ∈ signedCoreLabels, ((signedWeightMilli n : ℝ) / 1000) * ‖axialL2Projection n f‖ ^ 2

theorem signedCorePhysical_continuous : Continuous signedCorePhysical := by
  exact continuous_finsetSum _ (fun n _ =>
    continuous_const.mul ((axialL2Projection n).continuous.norm.pow 2))

private theorem signedCoreLabels_subset (S : Finset ℤ) (hCore : retainedPositiveLabels ⊆ S)
    (h4 : 4 ∈ S) : signedCoreLabels ⊆ finiteReflectedAxialRows S := by
  have hPos (n : ℤ) (hn : 0 ≤ n) (hn4 : n ≤ 4) : n ∈ insert 0 S := by
    rcases (show n = 0 ∨ n = 4 ∨ (1 ≤ n ∧ n ≤ 3) by omega) with rfl | rfl | h
    · simp
    · exact Finset.mem_insert_of_mem h4
    · apply Finset.mem_insert_of_mem (hCore ?_)
      simp [retainedPositiveLabels]
      omega
  intro n hn
  have h := Finset.mem_Icc.mp hn
  apply (mem_finiteReflectedAxialRows S n).mpr
  by_cases hp : 0 ≤ n
  · exact ⟨n, hPos n hp h.2, false, rfl⟩
  · exact ⟨-1-n, hPos _ (by omega) (by omega), true, by simp [outerLabel]⟩

private theorem rowAmplitude_sq_integrable (n : ℤ) (f : CellL2) :
    Integrable (fun y : Class43.TransverseCell => ‖rowAmplitude f y n‖ ^ 2) volume := by
  simpa only [rowAmplitude, ← norm_sq_eq_re_inner (𝕜 := ℂ)] using
    (L2.integrable_inner (𝕜 := ℂ) (transverseSectorForcing n f) (transverseSectorForcing n f)).re

private theorem integral_rowAmplitude_sq (n : ℤ) (f : CellL2) :
    (∫ y : Class43.TransverseCell, ‖rowAmplitude f y n‖ ^ 2) =
      ‖axialL2Projection n f‖ ^ 2 := by
  rw [← norm_transverseSectorForcing, norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner _ _)]
  simp only [rowAmplitude, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem comparisonSum_split (f : CellL2) (J : Finset ℤ) (hJ : signedCoreLabels ⊆ J) :
    (∑ n ∈ J, signedComparisonWeight n * ‖axialL2Projection n f‖ ^ 2) =
      signedCorePhysical f + ∑ n ∈ J, if n < -5 ∨ 5 ≤ n then axialTailTerm f n else 0 := by
  let T (n : ℤ) := if n ∈ signedCoreLabels then
    ((signedWeightMilli n : ℝ) / 1000) * ‖axialL2Projection n f‖ ^ 2 else 0
  have he (n : ℤ) : signedComparisonWeight n * ‖axialL2Projection n f‖ ^ 2 =
      T n + if n < -5 ∨ 5 ≤ n then axialTailTerm f n else 0 := by
    by_cases hn : n ∈ signedCoreLabels
    · have h : -5 ≤ n ∧ n ≤ 4 := Finset.mem_Icc.mp hn
      have hx : ¬ (n < -5 ∨ 5 ≤ n) := by omega
      simp [T, hn, signedComparisonWeight, h, hx]
    · have h : ¬ (-5 ≤ n ∧ n ≤ 4) := fun h => hn (Finset.mem_Icc.mpr h)
      have hx : n < -5 ∨ 5 ≤ n := by omega
      simp [T, hn, signedComparisonWeight, h, hx, axialTailTerm]
  simp only [he, Finset.sum_add_distrib]
  congr 1
  unfold signedCorePhysical
  exact (Finset.sum_subset hJ (f := T) (fun n _ hn => by simp [T, hn])).symm.trans
    (Finset.sum_congr rfl (fun n hn => by simp [T, hn]))

private theorem finiteReflectedPhysicalComparison (e : ℝ) (β : TransversePhase)
    (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (hCore : retainedPositiveLabels ⊆ S) (h4 : 4 ∈ S)
    (u : formGraph 0)
    (hu : AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 u)) :
    (signedCorePhysical (formGraphValue 0 u) + secondCenterPairing u) +
      (∑ n ∈ finiteReflectedAxialRows S, if n < -5 ∨ 5 ≤ n then
        axialTailTerm (formGraphValue 0 u) n else 0) ≤ dividedSignedForm e β u := by
  let J := finiteReflectedAxialRows S
  let f := formGraphValue 0 u
  let d (y : Class43.TransverseCell) :=
    ∑ n ∈ J, signedComparisonWeight n * ‖rowAmplitude f y n‖ ^ 2
  let k (y : Class43.TransverseCell) := secondCenterQuadratic y (rowAmplitude f y)
  let q (y : Class43.TransverseCell) :=
    ∑ r ∈ J, ∑ m ∈ J, conj (rowAmplitude f y r) * fullSignedAxialEntry y r m * rowAmplitude f y m
  have hd : Integrable d volume :=
    integrable_finsetSum _ (fun n _ => (rowAmplitude_sq_integrable n f).const_mul _)
  have hk : Integrable k volume := secondCenterQuadratic_physical_integrable f
  have hq : Integrable q volume := physicalSignedIntegrand_integrable f J
  have hpt (y : Class43.TransverseCell) : d y + (k y).re ≤ (q y).re :=
    finiteReflectedSigned_ge_comparison_and_secondCenter S hS hCore h4 y (rowAmplitude f y)
  have h := integral_mono_ae (hd.add hk.re) hq.re (Eventually.of_forall fun y =>
    show d y + RCLike.re (k y) ≤ RCLike.re (q y) by
      simpa only [RCLike.re_eq_complex_re] using hpt y)
  change (∫ y, d y + RCLike.re (k y)) ≤ ∫ y, RCLike.re (q y) at h
  rw [integral_add hd hk.re, integral_re hk, integral_re hq] at h
  have he : (∫ y, d y) = ∑ n ∈ J, signedComparisonWeight n * ‖axialL2Projection n f‖ ^ 2 := by
    unfold d
    rw [integral_finsetSum _ (fun n _ => (rowAmplitude_sq_integrable n f).const_mul _)]
    simp only [integral_const_mul, integral_rowAmplitude_sq]
  rw [he, comparisonSum_split f J (signedCoreLabels_subset S hCore h4)] at h
  rw [secondCenterPairing_eq_integral u, dividedSignedForm_eq_integral_finiteAxial e β J u hu]
  change (signedCorePhysical f + (∫ y, k y).re) + _ ≤ (∫ y, q y).re
  simp only [RCLike.re_eq_complex_re] at h
  linarith only [h]

/-- Removing the four literal second-harmonic center links leaves the
catalogue's five diagonal weights and a positive linear exterior tail. -/
theorem signedCorePhysical_add_exterior_le_dividedSignedForm_sub_secondCenter
    (e : ℝ) (β : TransversePhase) (u : formGraph 0) :
    signedCorePhysical (formGraphValue 0 u) + axialExteriorTail 5 (formGraphValue 0 u) ≤
      dividedSignedForm e β u - secondCenterPairing u := by
  let L (u : formGraph 0) := signedCorePhysical (formGraphValue 0 u) + secondCenterPairing u
  have hL : Continuous L := (signedCorePhysical_continuous.comp (formGraphValue 0).continuous).add
    secondCenterPairing_continuous
  have hFiltered (S : Finset ℤ) (hS : ∀ n ∈ S, 1 ≤ n) (hCore : retainedPositiveLabels ⊆ S)
      (v : formGraph 0)
      (hv : AxialL2SupportedOn (finiteReflectedAxialRows S : Set ℤ) (formGraphValue 0 v)) :
      L v + (∑ n ∈ finiteReflectedAxialRows S, if n < -5 ∨ 5 ≤ n then
        axialTailTerm (formGraphValue 0 v) n else 0) ≤ dividedSignedForm e β v := by
    let S' := insert 4 S
    have hS' : ∀ n ∈ S', 1 ≤ n := by
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · norm_num
      · exact hS n hn
    have hSub : S ⊆ S' := Finset.subset_insert _ _
    have hv' : AxialL2SupportedOn (finiteReflectedAxialRows S' : Set ℤ) (formGraphValue 0 v) := by
      intro n hn
      apply hv n
      intro hN
      obtain ⟨m, hm, s, he⟩ := (mem_finiteReflectedAxialRows S (n 0)).mp hN
      exact hn ((mem_finiteReflectedAxialRows S' (n 0)).mpr
        ⟨m, (Finset.insert_subset_insert 0 hSub) hm, s, he⟩)
    rw [← axialExteriorTail_eq_finite _ hv 5, axialExteriorTail_eq_finite _ hv' 5]
    exact finiteReflectedPhysicalComparison e β S' hS' (hCore.trans hSub) (by simp [S']) v hv'
  have h := add_axialExteriorTail_le_dividedSignedForm_of_finite e β 5 L hL
    (finiteSignedLower_of_finiteReflectedAxialRows e β 5 L hFiltered) u
  dsimp only [L] at h
  linarith only [h]

end PeriodicAcoustic.Class62

