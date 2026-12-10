import PeriodicAcoustic.Class71OpticalScaleUniform
import PeriodicAcoustic.Class71OpticalSliceEnvelopeBound

/-! The literal supremum of the weighted axial commutator sizes
selects the common high-energy cutoff. -/

noncomputable section

open Set UnitAddTorus
open scoped BigOperators ContDiff

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

theorem opticalPointwiseWeighted_range_bddAbove
    (bbar ρ₀ : C(Cell,ℝ)) (hb : ∀ x, 0 < bbar x)
    (C : TransverseCell → ℝ) (hC : ∀ y, 0 ≤ C y)
    (N : ℝ) (hN : ∀ y, C y ≤ N) :
    BddAbove (Set.range (fun y : TransverseCell =>
      C y*Real.sqrt (ρ₀ (axialCirclePoint 0 y))/bbar (axialCirclePoint 0 y))) := by
  obtain ⟨x₀,_,hx₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ : Set Cell).Nonempty)
    bbar.continuous.continuousOn
  let m := bbar x₀
  have hm : 0 < m := hb x₀
  have hN0 : 0 ≤ N := (hC 0).trans (hN 0)
  refine ⟨N*Real.sqrt ‖ρ₀‖/m,?_⟩
  rintro x ⟨y,rfl⟩
  let z := axialCirclePoint 0 y
  have hρmax : ρ₀ z ≤ ‖ρ₀‖ := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using ρ₀.norm_coe_le_norm z)
  change C y*Real.sqrt (ρ₀ z)/bbar z ≤ _
  calc
    _ ≤ N*Real.sqrt ‖ρ₀‖/bbar z := div_le_div_of_nonneg_right
      (mul_le_mul (hN y) (Real.sqrt_le_sqrt hρmax) (Real.sqrt_nonneg _) hN0) (hb z).le
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hN0 (Real.sqrt_nonneg _)) hm (hx₀ (mem_univ z))

theorem opticalPointwiseWeighted_budget_at_sup
    (bbar ρ₀ : C(Cell,ℝ)) (hb : ∀ x, 0 < bbar x) (hρ : ∀ x, 0 ≤ ρ₀ x)
    (C : TransverseCell → ℝ) (hC : ∀ y, 0 ≤ C y)
    (N : ℝ) (hN : ∀ y, C y ≤ N) :
    let K := sSup (Set.range (fun y : TransverseCell =>
      C y*Real.sqrt (ρ₀ (axialCirclePoint 0 y))/bbar (axialCirclePoint 0 y)))
    0 ≤ K ∧ ∀ y, (C y)^2*ρ₀ (axialCirclePoint 0 y)/(bbar (axialCirclePoint 0 y))^2 ≤ K^2 := by
  intro K
  have hBd := opticalPointwiseWeighted_range_bddAbove bbar ρ₀ hb C hC N hN
  let Q (y : TransverseCell) := C y*Real.sqrt (ρ₀ (axialCirclePoint 0 y))/bbar (axialCirclePoint 0 y)
  have hQ (y : TransverseCell) : 0 ≤ Q y := div_nonneg (mul_nonneg (hC y) (Real.sqrt_nonneg _)) (hb _).le
  have hSup (y : TransverseCell) : Q y ≤ K := le_csSup hBd (mem_range_self y)
  refine ⟨(hQ 0).trans (hSup 0),fun y => ?_⟩
  have h := pow_le_pow_left₀ (hQ y) (hSup y) 2
  simpa only [Q,div_pow,mul_pow,Real.sq_sqrt (hρ (axialCirclePoint 0 y))] using h

theorem opticalPointwiseSliceNorm_stationaryCholesky_has_bound
    {b : C(Cell,ℝ)} (D : HarmonicAxialOpticalSignData b) (c : TransversePhase)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j)) :
    ∃ N : ℝ, ∀ y, opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) (opticalSliceCholesky G hGc hGpos)
      (opticalHorizontalCoefficients_summable D c) y ≤ N := by
  let a := opticalHorizontalAxialCoefficient D c
  let q := opticalHorizontalDensityCoefficient D c
  let U (i j : Fin 2) := ‖opticalStationaryCholesky G hGc hGpos i j‖
  let N := Real.sqrt (∑ i : Fin 2, (∑ j : Fin 2, U i j*(∑' k, opticalAxialSliceCommEnvelope (a j) (q j) k))^2)
  refine ⟨N,fun y => ?_⟩
  exact opticalPointwiseSliceNorm_le_envelopes a q (opticalSliceCholesky G hGc hGpos)
    (opticalHorizontalCoefficients_summable D c) U y (fun i j => by
      change |opticalStationaryCholesky G hGc hGpos i j (axialCirclePoint 0 y)| ≤ U i j
      simpa only [Real.norm_eq_abs] using
        (opticalStationaryCholesky G hGc hGpos i j).norm_coe_le_norm (axialCirclePoint 0 y))

theorem exists_optical_physical_uniform_highEnergy_of_sup_strict_margin
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (c : TransversePhase) (dmax γ : ℝ) (hγ : 0 < γ)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) (opticalSliceCholesky G hGc hGpos)
      (opticalHorizontalCoefficients_summable D c)
    let K := sSup (Set.range (fun y : TransverseCell =>
      C y*Real.sqrt (ρ₀ (axialCirclePoint 0 y))/bbar (axialCirclePoint 0 y)))
    dmax*K < 2*Real.pi*Real.sqrt γ →
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ d, 0 < d → d ≤ dmax →
      NoFlatOn (opticalPhysicalField b ρ₀ G c d γ) (Ici E₀) := by
  intro bbar C K hGap
  obtain ⟨N,hN⟩ := opticalPointwiseSliceNorm_stationaryCholesky_has_bound D c G hGc hGpos
  have hbar (x : Cell) : 0 < bbar x := opticalHarmonicTorus_pos b hb hbpos x
  obtain ⟨hK,hBudget⟩ := opticalPointwiseWeighted_budget_at_sup bbar ρ₀ hbar (fun x => (hρpos x).le)
    C (fun _ => norm_nonneg _) N hN
  exact exists_optical_physical_uniform_highEnergy_of_strict_margin b ρ₀ hb hbpos hρs hρpos hρstat
    G hGc hGsym hGpos hG c dmax γ K hγ hK hDensity D hGap hBudget

end PeriodicAcoustic.Class71
