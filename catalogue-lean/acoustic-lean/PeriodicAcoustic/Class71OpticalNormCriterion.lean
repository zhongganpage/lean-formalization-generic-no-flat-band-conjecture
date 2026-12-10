import PeriodicAcoustic.Class71OpticalPointwiseNorm
import PeriodicAcoustic.Class71OpticalActualCriterion

/-! The literal optical commutator norm supplies the strict pointwise
criterion for the physical tensor. -/

noncomputable section

open UnitAddTorus Set
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43 Class67

attribute [local instance] circleHaarMeasureSpace

private theorem opticalDisplacementMatrix_axialRow_smooth
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b) (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : Phase => displacementMatrix D.forward (torusProjection p) 0 j) := by
  let a : C(Cell,ℝ) := ⟨D.forward 0,Complex.continuous_re.comp (D.hSmoothForward.complex_coord 0).continuous⟩
  have ha : ContDiff ℝ ∞ (a ∘ torusProjection) := D.hSmoothForward 0
  have h := realProfileDerivative_smooth a ha j
  change ContDiff ℝ ∞ (fun p : Phase =>
    (if (0 : Fin 3)=j then 1 else 0) + realProfileDerivative a ha j (torusProjection p))
  exact contDiff_const.add h

theorem opticalHorizontalAxialCoefficient_contDiff
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b) (c : TransversePhase) (j : Fin 2) :
    ContDiff ℝ ∞ (opticalHorizontalAxialCoefficient D c j ∘ torusProjection) := by
  unfold opticalHorizontalAxialCoefficient
  apply D.transportedProfile_contDiff
  change ContDiff ℝ ∞ (fun p : Phase => displacementMatrix D.forward (torusProjection p) 0 j.succ +
    c j*displacementMatrix D.forward (torusProjection p) 0 0)
  exact (opticalDisplacementMatrix_axialRow_smooth D j.succ).add
    (contDiff_const.mul (opticalDisplacementMatrix_axialRow_smooth D 0))

theorem opticalHorizontalDensityCoefficient_contDiff
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b) (c : TransversePhase) (j : Fin 2) :
    ContDiff ℝ ∞ (opticalHorizontalDensityCoefficient D c j ∘ torusProjection) := by
  unfold opticalHorizontalDensityCoefficient
  apply D.transportedProfile_contDiff
  change ContDiff ℝ ∞ (fun p : Phase =>
    (realProfileDerivative D.g D.hg j.succ (torusProjection p) +
      c j*realProfileDerivative D.g D.hg 0 (torusProjection p))/D.g (torusProjection p))
  exact ((realProfileDerivative_smooth D.g D.hg j.succ).add
    (contDiff_const.mul (realProfileDerivative_smooth D.g D.hg 0))).div D.hg
    (fun p => (D.hgPos (torusProjection p)).ne')

private theorem opticalSmooth_axialEnvelope_summable (b : C(Cell,ℝ))
    (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) :
    Summable (fun j => oppositeLagWeight 1 j * axialSliceEnvelope b b.continuous j) := by
  let hS := realComplexProfile_smooth b hb
  have hs (k : ℕ) : SmoothPeriodicScalar (fun x => (((realCoordinateDeriv 0)^[k] b) x : ℂ)) := by
    induction k with
    | zero => exact hS
    | succ k ih =>
      rw [Function.iterate_succ_apply',← coordinateDeriv_ofReal _ ih 0]
      exact ih.coordinateDerivative 0
  have hc := Complex.continuous_re.comp (hs 4).continuous
  obtain ⟨D₀,hD₀,h₀⟩ := (isCompact_range b.continuous).isBounded.exists_pos_norm_le
  obtain ⟨D₄,_,h₄⟩ := (isCompact_range hc).isBounded.exists_pos_norm_le
  let D := max D₀ D₄
  obtain ⟨_,_,h⟩ := exists_oppositeBudget_of_smooth 1 zero_lt_one
  exact (h b hS b.continuous D (hD₀.le.trans (le_max_left _ _))
    (fun x => by simpa only [Real.norm_eq_abs] using (h₀ (b x) ⟨x,rfl⟩).trans (le_max_left _ D₄))
    (fun x => by simpa only [Function.comp_apply,Complex.ofReal_re,Real.norm_eq_abs] using
      (h₄ _ ⟨x,rfl⟩).trans (le_max_right D₀ _))).1

theorem opticalHorizontalCoefficients_summable {b : C(Cell,ℝ)}
    (D : HarmonicAxialOpticalSignData b) (c : TransversePhase) (j : Fin 2) :
    Summable (opticalAxialSliceCommEnvelope (opticalHorizontalAxialCoefficient D c j)
      (opticalHorizontalDensityCoefficient D c j)) :=
  opticalAxialSliceCommEnvelope_summable _ _
    (opticalSmooth_axialEnvelope_summable _ (opticalHorizontalAxialCoefficient_contDiff D c j))
    (opticalSmooth_axialEnvelope_summable _ (opticalHorizontalDensityCoefficient_contDiff D c j))

set_option maxHeartbeats 950000 in
theorem exists_optical_physical_highEnergy_of_pointwise_norm
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (hGstat : ∀ i j, AxiallyStationary (opticalTransverseProfile G hGc i j))
    (H : Fin 2 → Fin 2 → C(Cell,ℝ))
    (H₀ : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hH : ∀ x i j, H i j x = H₀ (transversePoint x) i j)
    (hFact : ∀ j k, opticalTransverseProfile G hGc j k = ∑ i, H i j * H i k)
    (c : TransversePhase) (d γ K : ℝ) (hd : 0 < d) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b)
    (hGap : d*K < 2*Real.pi*Real.sqrt γ) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let B (y : TransverseCell) := bbar (axialCirclePoint 0 y)
    let R (y : TransverseCell) := ρ₀ (axialCirclePoint 0 y)
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) H₀ (opticalHorizontalCoefficients_summable D c)
    (∀ y, (C y)^2*R y/(B y)^2 ≤ K^2) →
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ NoFlatOn (opticalPhysicalField b ρ₀ G c d γ) (Ici E₀) := by
  intro bbar B R C hBudget
  have hbar (x : Cell) : 0 < bbar x := opticalHarmonicTorus_pos b hb hbpos x
  have hbarS : AxiallyStationary bbar := opticalHarmonicTorus_stationary b
  exact exists_optical_physical_highEnergy_of_slice_bounds b ρ₀ hb hbpos hρs hρpos hρstat
    G hGc hGsym hGpos hG hGstat H hFact c d γ K hd hγ hK hDensity D C hGap hBudget
    (opticalWeightedCommutatorRows_slice_norm b bbar ρ₀ hbar hρpos hbarS hρstat H H₀ hH D c
      (opticalHorizontalCoefficients_summable D c))

end PeriodicAcoustic.Class71

