import PeriodicAcoustic.Class71OpticalScaleField
import PeriodicAcoustic.Class71OpticalActualAxialCost
import PeriodicAcoustic.Class71OpticalPointwiseCriterion
import PeriodicAcoustic.Class71OpticalPhysicalExclusion

/-! The pointwise optical window excludes flat energies for the literal
ordinary-mass tensor with matched density. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalStationaryEntry_smooth
    (b : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (c : TransversePhase) (d : ℝ) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (stationaryField b (scaleTransverseTensor G (d^2)) c x i j : ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply ContDiff.add
  · by_cases hij : i = 0 ∧ j = 0
    · change ContDiff ℝ ∞ (fun x : Phase => b (torusProjection x)) at hb
      simpa [hij] using hb
    · simpa only [hij,ite_false] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase => (0 : ℝ)))
  · apply ContDiff.sum
    intro l _
    apply ContDiff.sum
    intro m _
    have h := hG l m
    change ContDiff ℝ ∞ (fun x : Phase => G (transversePoint (torusProjection x)) l m) at h
    have hs : ContDiff ℝ ∞ (fun x : Phase =>
        scaleTransverseTensor G (d^2) (transversePoint (torusProjection x)) l m) :=
      contDiff_const.mul h
    exact (contDiff_const.mul hs).mul contDiff_const

set_option maxHeartbeats 1100000 in
theorem exists_optical_physical_highEnergy_of_slice_bounds
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (hGstat : ∀ i j, AxiallyStationary (opticalTransverseProfile G hGc i j))
    (H : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hFact : ∀ j k, opticalTransverseProfile G hGc j k = ∑ i, H i j * H i k)
    (c : TransversePhase) (d γ K : ℝ) (hd : 0 < d) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b)
    (C : TransverseCell → ℝ) (hGap : d*K < 2*Real.pi*Real.sqrt γ) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let B (y : TransverseCell) := bbar (axialCirclePoint 0 y)
    let R (y : TransverseCell) := ρ₀ (axialCirclePoint 0 y)
    let hbar (x : Cell) : 0 < bbar x := opticalHarmonicTorus_pos b hb hbpos x
    let J := opticalConjugatedSign D.U
    let JG := opticalConjugatedSignGraph D.UG
    let X := opticalWeightedCommutatorRows bbar ρ₀ hbar hρpos H J JG c
    (∀ y, (C y)^2*R y/(B y)^2 ≤ K^2) →
    (∀ u : formGraph 0, ∀ᵐ y ∂(volume : Measure TransverseCell),
      (∫ t : UnitAddCircle, ∑ i, ‖X u i (axialCirclePoint t y)‖^2) ≤
        ((C y)^2/(B y/R y)) * ∫ t : UnitAddCircle, ‖formGraphValue 0 u (axialCirclePoint t y)‖^2) →
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ NoFlatOn (opticalPhysicalField b ρ₀ G c d γ) (Ici E₀) := by
  intro bbar B R hbar J JG X hBudget hSlice
  let A := opticalPhysicalField b ρ₀ G c d γ
  let B₀ := stationaryField b (scaleTransverseTensor G (d^2)) c
  let ρ (x : Cell) := ρ₀ x-γ*b x
  let f (x : Cell) := Real.sqrt (ρ x)⁻¹
  have hfPos (x : Cell) : 0 < f x := Real.sqrt_pos.2 (inv_pos.mpr (hDensity x))
  have hρS : ContDiff ℝ ∞ (ρ ∘ torusProjection) := hρs.sub (contDiff_const.mul hb)
  have hf : SmoothPeriodicScalar (fun x => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((hρS.inv (fun x => (hDensity (torusProjection x)).ne')).sqrt
        (fun x => (inv_pos.mpr (hDensity (torusProjection x))).ne'))
  have hSq (x : Cell) : f x^2 = (ρ x)⁻¹ := Real.sq_sqrt (inv_pos.mpr (hDensity x)).le
  have hGauge (x : Cell) : 1/f x^2 = ρ₀ x-γ*b x := by rw [hSq,one_div,inv_inv]
  have hScale (x : Cell) (i j : Fin 3) : A x i j = B₀ x i j*f x^2 := by
    change B₀ x i j/ρ x = B₀ x i j*f x^2
    rw [hSq,div_eq_mul_inv]
  have hGc' (i j : Fin 2) : Continuous (fun y => scaleTransverseTensor G (d^2) y i j) :=
    continuous_const.mul (hGc i j)
  have hBc := stationaryField_continuous b _ c b.continuous hGc'
  have hB : BoundedField B₀ := continuous_boundedField hBc
  have hBs := opticalStationaryEntry_smooth b hb G hGc hG c d
  have hfc : Continuous f := Complex.continuous_re.comp hf.continuous
  have hAc (i j : Fin 3) : Continuous (fun x => A x i j) := by
    simp_rw [hScale]
    exact (hBc i j).mul (hfc.pow 2)
  have hA := continuous_boundedField hAc
  have hScaledPos (y : TransverseCell) (z : Fin 2 → ℝ) (hz : z ≠ 0) :
      0 < ∑ i, ∑ j, scaleTransverseTensor G (d^2) y i j*(z i*z j) := by
    have he (i j : Fin 2) : scaleTransverseTensor G (d^2) y i j*(z i*z j) =
        d^2*(G y i j*(z i*z j)) := by unfold scaleTransverseTensor; ring
    simp_rw [he,← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos hd) (hGpos y z hz)
  have hBpos : positiveField B₀ := stationaryField_positive b _ c hbpos hScaledPos
  have hApos : positiveField A := by
    intro x z hz
    simp_rw [hScale]
    have hForm (i j : Fin 3) : B₀ x i j*f x^2*(z i*z j) = f x^2*(B₀ x i j*(z i*z j)) := by ring
    simp_rw [hForm,← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos (hfPos x)) (hBpos x z hz)
  obtain ⟨e,he,hEll⟩ := (positiveField_iff_uniform hAc).mp hApos
  let W := opticalGaugeCorrection B₀ f hBs hf hfPos
  obtain ⟨Ca,hCa,hAxCost⟩ := D.exists_axialQuadraticCost hb hbpos
  obtain ⟨E₀,hE₀,hI⟩ := exists_opticalPointwise_injective_highEnergy b ρ₀ W hb hbpos hρs hρpos
    hρstat G hGc hGsym hG hGstat H hFact c d γ K hd.le hγ hK hB D C hGap Ca hCa hAxCost hBudget hSlice
  refine ⟨E₀,hE₀,(noFlatOn_iff_not_flat _ _).mpr (fun E hE => ?_)⟩
  exact optical_physical_not_flat_of_matchedGraph A hA e he hEll b ρ₀ G hGsym c d γ hγ.le hB hBs
    f hf hfPos hScale hGauge E (hE₀.trans hE) 0 (hI E hE 0)

end PeriodicAcoustic.Class71

