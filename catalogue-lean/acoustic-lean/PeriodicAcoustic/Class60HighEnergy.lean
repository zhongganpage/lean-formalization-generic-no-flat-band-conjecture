import PeriodicAcoustic.Class60FullCentralShell
import PeriodicAcoustic.Class60FullFarAxial
import PeriodicAcoustic.ComplexPencilInvertibility
import PeriodicAcoustic.PointwiseArrayEllipticity

/-! Uniform high-energy physical invertibility from positive transverse
line tests in a stationary geometry. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators

namespace PeriodicAcoustic.Class60

attribute [local instance] circleHaarMeasureSpace

private theorem stationaryTensor_positive (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (hα : ∀ x, 0 < A.field x 0 0) :
    positiveField (stationaryTensor A C hC).field := by
  intro x v hv
  have hf : (∑ i, ∑ j, (stationaryTensor A C hC).field x i j * (v i * v j)) =
      A.field x 0 0 * (v 0) ^ 2 + transverseBilinear C (Fin.tail v) (Fin.tail v) := by
    have h01 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    simp only [Fin.sum_univ_succ, stationaryTensor_field_axial, stationaryTensor_field_transverse,
      stationaryTensor_field_axial_transverse, stationaryTensor_field_transverse_axial,
      transverseBilinear, Fin.tail, h01, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    ring
  rw [hf]
  by_cases hz : Fin.tail v = 0
  · have hv0 : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact congrFun hz j
    rw [hz]
    simpa only [transverseBilinear, Pi.zero_apply, zero_mul, mul_zero, add_zero] using
      mul_pos (hα x) (sq_pos_of_ne_zero hv0)
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (hα x).le (sq_nonneg _)) (hpos (Fin.tail v) hz)

private theorem stationaryTensor_axial_lower (A : TrigTensor) (C : Fin 2 → Fin 2 → ℝ)
    (hC : ∀ i j, C i j = C j i) {c : ℝ} (hc : RealElliptic (stationaryTensor A C hC).field c) :
    ∀ x, c ≤ A.field x 0 0 := by
  intro x
  have h := hc x (![1, 0, 0] : Fin 3 → ℝ)
  simpa [Fin.sum_univ_succ] using h

private theorem exists_suitable_axialCutoff (A : TrigTensor) (a c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℝ, 1 ≤ N ∧ |a| < N ∧ stationaryAxialBand A + |a| ≤ N ∧
      δ ≤ 2 * c * (N - |a|) - (stationaryShifts A).card *
        (stationaryAxialCoefficientCap A * stationaryAxialBand A ^ 2 / (4 * (N - |a|))) ∧
      (stationaryShifts A).card * fullLocalizationEntryCap A a N ≤ δ / 4 := by
  let S := stationaryShifts A
  let W := stationaryAxialBand A
  let M := stationaryAxialCoefficientCap A
  let J := (S.card : ℝ) * M * (1 + 2 * |a|) * (5 + W) * Real.pi ^ 2 * W ^ 2 / 8
  let B := (S.card : ℝ) * (M * W ^ 2 / 4)
  let t := |a| + W + 1 + (δ + B) / (2 * c) + 4 * J / δ
  have hW : 0 ≤ W := by unfold W stationaryAxialBand; positivity
  have hM : 0 ≤ M := by unfold M stationaryAxialCoefficientCap; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have ht₁ : 0 ≤ (δ + B) / (2 * c) := by positivity
  have ht₂ : 0 ≤ 4 * J / δ := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt t
  let N : ℝ := n
  have ht : |a| + W + 1 + (δ + B) / (2 * c) + 4 * J / δ < N := hn
  have hN : 1 ≤ N := by linarith only [ht, abs_nonneg a, hW, ht₁, ht₂]
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hFar : 1 ≤ N - |a| := by linarith only [ht, hW, ht₁, ht₂]
  have hGap : 0 < N - |a| := zero_lt_one.trans_le hFar
  have hNC : stationaryAxialBand A + |a| ≤ N := by
    change W + |a| ≤ N
    linarith only [ht, ht₁, ht₂]
  have hBar : B / (N - |a|) ≤ B := by
    apply (div_le_iff₀ hGap).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hFar hB
  have hf : (δ + B) / (2 * c) ≤ N - |a| := by linarith only [ht, hW, ht₂]
  have hf' := (div_le_iff₀ (mul_pos (by norm_num : 0 < (2 : ℝ)) hc)).mp hf
  have hi : 4 * J / δ ≤ N := by linarith only [ht, abs_nonneg a, hW, ht₁]
  have hi' := (div_le_iff₀ hδ).mp hi
  refine ⟨N, hN, sub_pos.mp hGap, hNC, ?_, ?_⟩
  · have hg : δ ≤ 2 * c * (N - |a|) - B / (N - |a|) := by nlinarith only [hf', hBar]
    convert hg using 1
    dsimp only [B, S, W, M]
    field_simp [hGap.ne']
  · have hed : (stationaryShifts A).card * fullLocalizationEntryCap A a N = J / N := by
      dsimp only [fullLocalizationEntryCap, J, S, W, M]
      ring
    rw [hed]
    apply (div_le_iff₀ hNpos).mpr
    nlinarith only [hi']

set_option maxHeartbeats 1000000 in
/-- At one common normalized complex axial phase, the physical weak
pencil is invertible for every real transverse phase above one threshold. -/
theorem exists_stationaryTensor_isUnit_highEnergy (A : TrigTensor)
    (C : Fin 2 → Fin 2 → ℝ) (hC : ∀ i j, C i j = C j i)
    (hpos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < transverseBilinear C x x)
    (hα : ∀ x, 0 < A.field x 0 0) (a θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ)
    (hline : ∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q ≠ 0 →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm (stationaryLineAverage A q) a θ F u)
    (hzero : (∀ q ∈ shellSymShifts (stationaryTransverseShifts A), q = 0) →
      ∀ (F : Finset Index) (u : Index → ℂ), δ * (∑ n ∈ F, ‖u n‖ ^ 2) ≤
        stationarySignedFiniteForm A a θ F u) :
    ∃ e₀ : ℝ, ∀ e ≥ e₀, ∀ β : Fin 2 → ℝ,
      IsUnit (complexFormPencil (stationaryTensor A C hC).field
        (stationaryTensor A C hC).boundedField (Class56.physicalScale * e)
          (normalizedStationaryPhase a θ β)) := by
  let D := stationaryTensor A C hC
  obtain ⟨c, hc, hell⟩ := (positiveField_iff_uniform D.field_continuous).mp
    (stationaryTensor_positive A C hC hpos hα)
  have hmat := stationaryTensor_axial_lower A C hC hell
  obtain ⟨N, hN, hFarN, hBand, hFarGap, hImsGap⟩ := exists_suitable_axialCutoff A a c δ hc hδ
  let B := centralSignedWindowLoss A a θ N δ
  let L := 1 + 4 * |B| / δ
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hCenGap : B / L ≤ δ / 4 := by
    have h : 4 * |B| / δ ≤ L := le_add_of_nonneg_left zero_le_one
    have h' := (div_le_iff₀ hδ).mp h
    apply (div_le_iff₀ hLpos).mpr
    nlinarith only [h', le_abs_self B]
  refine ⟨anisotropicShellCutoff C (stationaryTransverseShifts A) L, fun e he β => ?_⟩
  apply (isUnit_complexFormPencil_iff_omitted D.field D.boundedField hc hell _ _).mpr
  rintro ⟨u, hune, hu⟩
  let f := mFourierCoeff (formGraphValue 0 u)
  let y := axialFourierMask (axialCutoffLow N) f
  let z := axialFourierMask (axialCutoffHigh N) f
  let m := ‖formGraphValue 0 u‖ ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have hf : Summable fun n : Index => ‖f n‖ ^ 2 := (hasSum_sq_mFourierCoeff _).summable
  have hpart : fourierSquareMass y + fourierSquareMass z = m := by
    exact (axialFourierMask_cutoff_mass_partition N f hf).trans (fourierSquareMass_coeff _)
  have hFarZ : δ * fourierSquareMass z ≤ stationarySignedFourierForm A a θ z :=
    (mul_le_mul_of_nonneg_right hFarGap (tsum_nonneg fun _ => sq_nonneg _)).trans
      (stationarySignedFourierForm_far_lower A a θ N c hθ hFarN hBand hc.le hmat u)
  have hCen :=
    stationarySignedFourierForm_central_lower A C hC hpos a θ N hθ (zero_lt_one.trans_le hN) β
      hL hδ.le he hline hzero u hu
  have hCenY : δ * fourierSquareMass y - (δ / 4) * m ≤ stationarySignedFourierForm A a θ y := by
    have h := mul_le_mul_of_nonneg_right hCenGap hm
    change δ * fourierSquareMass y - (B / L) * m ≤ stationarySignedFourierForm A a θ y at hCen
    linarith only [h, hCen]
  have hErr := stationaryFourierLocalizationError_abs_le A a θ N hθ hN hBand u
  have hErr' : -stationaryFourierLocalizationError A a θ N f ≤ (δ / 4) * m :=
    (neg_le_abs _).trans (hErr.trans (mul_le_mul_of_nonneg_right hImsGap hm))
  have hzeroForm : stationarySignedFourierForm A a θ f = 0 :=
    stationarySignedFourierForm_eq_zero_of_kernel A C hC a θ e hθ.ne' β u hu
  have hloc : stationarySignedFourierForm A a θ f = stationarySignedFourierForm A a θ y +
      stationarySignedFourierForm A a θ z + stationaryFourierLocalizationError A a θ N f :=
    stationarySignedFourierForm_localization A a θ N hθ.ne' u
  have hsum : δ * (fourierSquareMass y + fourierSquareMass z) ≤ (δ / 2) * m := by
    linarith only [hzeroForm, hloc, hFarZ, hCenY, hErr']
  rw [hpart] at hsum
  have hval : formGraphValue 0 u ≠ 0 := by
    intro hv
    apply hune
    apply (formGraphEquiv 0).injective
    apply FormVector.val_injective 0
    change formGraphValue 0 u = formGraphValue 0 0
    rw [map_zero]
    exact hv
  have hmp : 0 < m := sq_pos_of_pos (norm_pos_iff.mpr hval)
  nlinarith only [hsum, mul_pos hδ hmp]

end PeriodicAcoustic.Class60
