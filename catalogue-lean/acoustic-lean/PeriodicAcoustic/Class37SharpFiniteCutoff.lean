import PeriodicAcoustic.Class37AxialSliceFactorNegative
import PeriodicAcoustic.Class37AxialSliceGraph
import PeriodicAcoustic.Class37ExteriorEstimate
import PeriodicAcoustic.Class37CentralPanelGap
import PeriodicAcoustic.Class37AxialDegreeShear

/-! The finite-degree signed gap on the physical weak graph with central
cutoff floor(M/2), followed by the strong-transverse Schur argument. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ComplexConjugate ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class37

open Class31 Class35 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The finite-degree positive half estimate for the actual weak form. -/
theorem axialAnticommutatorValue_lower_positive_of_degree
    {α : Cell → ℝ} (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M ≤ 2*(N+1))
    {u : formGraph 0} (hu : AxialL2SupportedOn (Ioi (N : ℤ)) (formGraphValue 0 u)) :
    2*Real.pi*(2*((N : ℝ)+1)-M)*a*‖formGraphValue 0 u‖^2 ≤
      axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  have h := axialAnticommutatorValue_lower_of_slice α hα (2*Real.pi*(2*((N : ℝ)+1)-M)*a)
    1 (Ioi (N : ℤ)) (u := u) (hu := hu) ?_
  · simpa only [one_mul] using h
  intro J z y hJ
  dsimp only
  simp only [classicalFourierPolynomial_on_axial_slice,one_mul,← mul_assoc]
  simpa only [← mul_assoc] using axialSlice_finiteMode_anticommutator_lower J (fun n => n 0)
    (fun n => z n*mFourier (fun j : Fin 2 => n j.succ) y) hα ha hfloor hdegree hMN y hJ

/-- The negative half estimate has the opposite sign and the same gap. -/
theorem axialAnticommutatorValue_lower_negative_of_degree
    {α : Cell → ℝ} (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M ≤ 2*(N+1))
    {u : formGraph 0} (hu : AxialL2SupportedOn (Iio (-(N : ℤ))) (formGraphValue 0 u)) :
    2*Real.pi*(2*((N : ℝ)+1)-M)*a*‖formGraphValue 0 u‖^2 ≤
      -axialAnticommutatorValue (axialProfileMultiplier α hα) u := by
  have h := axialAnticommutatorValue_lower_of_slice α hα (2*Real.pi*(2*((N : ℝ)+1)-M)*a)
    (-1) (Iio (-(N : ℤ))) (u := u) (hu := hu) ?_
  · simpa only [neg_one_mul] using h
  intro J z y hJ
  dsimp only
  simp only [classicalFourierPolynomial_on_axial_slice,neg_one_mul]
  rw [integral_neg]
  simpa only [← mul_assoc] using axialSlice_finiteMode_anticommutator_lower_negative J (fun n => n 0)
    (fun n => z n*mFourier (fun j : Fin 2 => n j.succ) y) hα ha hfloor hdegree hMN y hJ

/-- The linked weak pencil has the exact degree-dependent signed gap
at every positive imaginary height when its two outer halves decouple. -/
theorem stationaryField_outerSign_im_lower_of_sharp_cutoff
    (α : Cell → ℝ) (hα : Continuous α) {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hG : ∀ y i j, G y i j = G y j i) (b c : Fin 2 → ℝ)
    (hA : BoundedField (stationaryField α G c)) (hB : BoundedField (stationaryField 0 G c))
    (E : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {M N : ℕ} (hdegree : AxialProfileDegree M α) (hMN : M < 2*(N+1))
    {u : formGraph 0} (hu : axialBandGraphProjection N u = 0) :
    let P := complexFormPencil (stationaryField α G c) hA E
      (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
    τ*(2*Real.pi*(2*((N : ℝ)+1)-M)*a)*‖formGraphValue 0 u‖^2 ≤
      (inner ℂ (outerAxialSign u) (P u)).im := by
  apply stationaryField_outerSign_im_lower_of_halves α hα G hG b c hA hB E hτ hdegree hMN _ hu
  · exact axialAnticommutatorValue_lower_positive_of_degree hα ha hfloor hdegree hMN.le
      (positiveAxialPart_outerSupport hu)
  · exact axialAnticommutatorValue_lower_negative_of_degree hα ha hfloor hdegree hMN.le
      (negativeAxialPart_outerSupport hu)

/-- The degree-based cutoff in the all-energy closed-slope theorem
requires exactly the labels from minus floor(M/2) to floor(M/2).
The supplied central gap may be the variable or constant phase panel. -/
theorem closedSlopeField_allEnergy_of_sharp_cutoff
    (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ α x)
    {M : ℕ} (hdegree : AxialProfileDegree M α)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {g τ : ℝ} (hg : 0 < g) (hτ : 0 < τ)
    (hcenter : ∀ (c : TransversePhase) (E : ℝ), ∃ b, CentralReferenceWeakGap G hG (M/2) b c E g) :
    let N := M/2
    let s := (τ : ℂ)*Complex.I
    let κ := τ*(2*Real.pi*(2*((N : ℝ)+1)-M)*a)
    let B := smoothAxialSupBudget N s α hs
    ∀ R > (B+B^2/κ)/g, ∀ (c : TransversePhase) (ψ : Cell → ℝ),
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) → ∀ E : ℝ,
        ¬ Flat (closedSlopeField α (scaleTransverseTensor G R) c ψ) E := by
  let N := M/2
  let s := (τ : ℂ)*Complex.I
  let κ := τ*(2*Real.pi*(2*((N : ℝ)+1)-M)*a)
  have hMN : M < 2*(N+1) := by dsimp only [N]; omega
  have hMNreal : (M : ℝ) < 2*((N : ℝ)+1) := by exact_mod_cast hMN
  have hκ : 0 < κ := mul_pos hτ (mul_pos (mul_pos (by positivity) (sub_pos.mpr hMNreal)) ha)
  have hS (u : formGraph 0) (hu : axialBandGraphProjection N u = 0) :
      axialBandGraphProjection N (outerAxialSign u) = 0 ∧
        ‖formGraphValue 0 (outerAxialSign u)‖ ≤ ‖formGraphValue 0 u‖ :=
    ⟨outerAxialSign_preserves_outer hu,(outerAxialSign_value_norm hu).le⟩
  have houter (ψ : Cell → ℝ) (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection)) :
      UniformLinkedOuterGap (transportedAxialProfile α ψ) (transportedAxialProfile_continuous α ψ hs hψ)
        G hG N s κ outerAxialSign := by
    let β := transportedAxialProfile α ψ
    let hβ := transportedAxialProfile_continuous α ψ hs hψ
    have hβFloor (x : Cell) : a ≤ β x := hfloor _
    intro R _ b c E u hu
    have hsym (y : TransverseCell) (i j : Fin 2) :
        scaleTransverseTensor G R y i j = scaleTransverseTensor G R y j i := by
      change R*G y i j = R*G y j i
      rw [hGsym]
    exact stationaryField_outerSign_im_lower_of_sharp_cutoff β hβ ha hβFloor
      (scaleTransverseTensor G R) hsym b c (scaledStationaryFieldBounded β hβ G hG R c)
      (transverseReferenceBounded _ (scaleTransverseTensor_continuous G hG R) c)
      E hτ.le (transportedAxialProfile_degree hs hp hψ hdegree) hMN hu
  exact closedSlopeField_allEnergy_of_strongTransverse α hs (fun x => ha.trans_le (hfloor x))
    G hG hGsym hGpos N s outerAxialSign hg hκ hcenter hS houter

end PeriodicAcoustic.Class37
