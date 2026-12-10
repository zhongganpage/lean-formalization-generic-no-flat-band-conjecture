import PeriodicAcoustic.Class62HorizontalMass
import PeriodicAcoustic.Class62InfiniteWeightedRows
import PeriodicAcoustic.Class59HighEndpoint

/-! Once the rounded error matrix is tied to the physical removed term,
its strict weighted row bound gives injectivity for the original tensor. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class62

open Class37 Class59 Class65

theorem signedWeightMilli_pos (n : ℤ) : 0 < signedWeightMilli n := by
  unfold signedWeightMilli
  split <;> decide

theorem normalizedPencil_injective_of_physical_strictComparison
    (e : ℝ) (β : TransversePhase) (ρ : ℝ) (hρ : ρ < 1)
    (hError : ∀ u : formGraph 0, normalizedPencil e β u = 0 →
      -secondCenterPairing u ≤ ρ * signedCorePhysical (formGraphValue 0 u)) :
    Function.Injective (normalizedPencil e β) := by
  have hZero (u : formGraph 0) (hu : normalizedPencil e β u = 0) : u = 0 := by
    let f := formGraphValue 0 u
    have hI := signedCorePhysical_add_exterior_le_dividedSignedForm_sub_secondCenter e β u
    rw [dividedSignedForm_of_kernel e β u hu, zero_sub] at hI
    have hc : 0 ≤ signedCorePhysical f := by
      unfold signedCorePhysical
      positivity
    have ht : 0 ≤ axialExteriorTail 5 f := axialExteriorTail_nonneg 5 f
    have hErr := hError u hu
    change -secondCenterPairing u ≤ ρ * signedCorePhysical f at hErr
    change signedCorePhysical f + axialExteriorTail 5 f ≤ -secondCenterPairing u at hI
    have hC0 : signedCorePhysical f = 0 := by
      by_contra h
      have hpos : 0 < (1-ρ)*signedCorePhysical f := mul_pos (sub_pos.mpr hρ)
        (lt_of_le_of_ne hc (Ne.symm h))
      linarith only [hI,hErr,hpos,ht]
    have hT0 : axialExteriorTail 5 f = 0 := by
      rw [hC0, zero_add] at hI
      rw [hC0, mul_zero] at hErr
      exact le_antisymm (hI.trans hErr) ht
    have hRows (n : ℤ) : axialL2Projection n f = 0 := by
      by_cases hn : n ∈ signedCoreLabels
      · have hSum := Finset.single_le_sum (f := fun m : ℤ =>
          ((signedWeightMilli m : ℝ) / 1000) * ‖axialL2Projection m f‖ ^ 2)
          (fun _ _ => by positivity) hn
        change ((signedWeightMilli n : ℝ) / 1000) * ‖axialL2Projection n f‖ ^ 2 ≤
          signedCorePhysical f at hSum
        rw [hC0] at hSum
        have hw : 0 < ((signedWeightMilli n : ℝ) / 1000) := by
          exact div_pos (by exact_mod_cast signedWeightMilli_pos n) (by norm_num)
        by_contra hz
        exact (not_lt_of_ge hSum) (mul_pos hw (sq_pos_of_pos (norm_pos_iff.mpr hz)))
      · have hOutside : n < -5 ∨ 5 ≤ n := by
          simp only [signedCoreLabels, Finset.mem_Icc] at hn
          omega
        have hMo : axialMomentumReal n ≠ 0 := by
          have hh : (2*(n : ℝ)+1) ≠ 0 := by
            exact_mod_cast (show (2*n+1 : ℤ) ≠ 0 by omega)
          unfold axialMomentumReal
          intro h
          exact hh (by linarith)
        have hSum := axialTailTerm_le_exterior (summable_axialTailTerm u) 5 n hOutside
        change axialTailTerm f n ≤ axialExteriorTail 5 f at hSum
        rw [hT0] at hSum
        by_contra hz
        exact (not_lt_of_ge hSum) (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hMo))
          (sq_pos_of_pos (norm_pos_iff.mpr hz)))
    apply formGraph_zero_of_value_zero 0
    apply mFourierBasis.repr.injective
    apply lp.ext
    funext n
    simp only [mFourierBasis_repr]
    have h := congrArg (fun f : CellL2 => mFourierCoeff f n) (hRows (n 0))
    simpa only [axialL2Projection_coeff, eq_self, ite_true] using h
  intro u v huv
  apply sub_eq_zero.mp
  exact hZero (u-v) (by rw [map_sub, huv, sub_self])

/-- The exact finite set of axial rows, with all vertical layers. -/
abbrev SignedCoreRow := Fin 10 × ℤ

def signedCoreAxial (i : Fin 10) : ℤ := (i.val : ℤ)-5

private theorem signedCoreAxial_injective : Function.Injective signedCoreAxial := by
  intro i j h
  apply Fin.ext
  unfold signedCoreAxial at h
  omega

def signedCoreRowWeight (i : SignedCoreRow) : ℝ := (signedWeightMilli (signedCoreAxial i.1) : ℝ) / 1000

def signedCoreRowNorm (f : CellL2) (i : SignedCoreRow) : ℝ :=
  ‖horizontalFourierRow f (signedCoreAxial i.1) i.2‖

theorem signedCoreRowWeight_nonneg (i : SignedCoreRow) : 0 ≤ signedCoreRowWeight i := by
  unfold signedCoreRowWeight
  positivity

private theorem signedWeightMilli_le_2000 (n : ℤ) : signedWeightMilli n ≤ 2000 := by
  unfold signedWeightMilli
  split <;> decide

private theorem signedCoreRowWeight_le_two (i : SignedCoreRow) : signedCoreRowWeight i ≤ 2 := by
  unfold signedCoreRowWeight
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1000)).mpr
  have h : (signedWeightMilli (signedCoreAxial i.1) : ℝ) ≤ 2000 := by
    exact_mod_cast signedWeightMilli_le_2000 (signedCoreAxial i.1)
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- The harmonic row diagonal is summable for every physical profile. -/
theorem summable_signedCoreRowMass (f : CellL2) :
    Summable (fun i : SignedCoreRow => signedCoreRowWeight i * signedCoreRowNorm f i ^ 2) := by
  have hi : Function.Injective (fun p : SignedCoreRow => (signedCoreAxial p.1,p.2)) := by
    rintro ⟨n,r⟩ ⟨m,s⟩ h
    exact Prod.ext (signedCoreAxial_injective (congrArg (fun p : ℤ × ℤ => p.1) h))
      (congrArg (fun p : ℤ × ℤ => p.2) h)
  refine summable_of_sum_le (c := 2*‖f‖ ^ 2)
    (fun i => mul_nonneg (signedCoreRowWeight_nonneg i) (sq_nonneg _)) ?_
  intro K
  have h := (hasSum_horizontalFourierRow_norm_sq f).summable.sum_le_tsum
    (K.image (fun p : SignedCoreRow => (signedCoreAxial p.1,p.2))) (fun _ _ => sq_nonneg _)
  rw [(hasSum_horizontalFourierRow_norm_sq f).tsum_eq,
    Finset.sum_image (fun _ _ _ _ hEq => hi hEq)] at h
  calc
    _ ≤ ∑ i ∈ K, 2*signedCoreRowNorm f i ^ 2 :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (signedCoreRowWeight_le_two i) (sq_nonneg _))
    _ = 2*(∑ i ∈ K, signedCoreRowNorm f i ^ 2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

theorem signedCorePhysical_eq_tsum (f : CellL2) :
    signedCorePhysical f = ∑' i : SignedCoreRow, signedCoreRowWeight i * signedCoreRowNorm f i ^ 2 := by
  rw [(summable_signedCoreRowMass f).tsum_prod, tsum_fintype, signedCorePhysical_eq_horizontal]
  simp only [signedCoreRowWeight, signedCoreRowNorm, tsum_mul_left]
  have hCore : signedCoreLabels = (Finset.univ : Finset (Fin 10)).image signedCoreAxial := by
    ext n
    simp only [signedCoreLabels, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      let j : Fin 10 := ⟨(n+5).toNat, by omega⟩
      exact ⟨j, by dsimp [j, signedCoreAxial]; omega⟩
    · rintro ⟨j,rfl⟩
      have h := j.isLt
      unfold signedCoreAxial
      omega
  rw [hCore, Finset.sum_image (fun _ _ _ _ h => signedCoreAxial_injective h)]

theorem normalizedPencil_injective_of_rounded_row_majorant (e : ℝ) (β : TransversePhase)
    (R : SignedCoreRow → SignedCoreRow → ℝ) (x : SignedCoreRow → ℝ) (ρ : ℝ)
    (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) (hR : ∀ i j, 0 ≤ R i j)
    (hSymm : ∀ i j, R i j = R j i) (hx : ∀ i, 0 < x i)
    (hRowSum : ∀ i, Summable (fun j => R i j * x j))
    (hRow : ∀ i, (∑' j, R i j * x j) ≤ ρ * signedCoreRowWeight i * x i)
    (hPhys : ∀ u : formGraph 0, normalizedPencil e β u = 0 →
      let z := signedCoreRowNorm (formGraphValue 0 u)
      (-secondCenterPairing u) ≤ ∑' p : SignedCoreRow × SignedCoreRow, R p.1 p.2 * z p.1 * z p.2) :
    Function.Injective (normalizedPencil e β) := by
  apply normalizedPencil_injective_of_physical_strictComparison e β ρ hρ
  intro u hu
  let f := formGraphValue 0 u
  obtain ⟨_, hUpper⟩ := summable_weighted_row_quadratic R x (signedCoreRowNorm f)
    signedCoreRowWeight ρ hR hSymm hx (fun _ => norm_nonneg _) (fun i => mul_nonneg hρ₀ (signedCoreRowWeight_nonneg i))
    hRowSum hRow (summable_signedCoreRowMass f)
  rw [← signedCorePhysical_eq_tsum f] at hUpper
  exact (hPhys u hu).trans hUpper

end PeriodicAcoustic.Class62

