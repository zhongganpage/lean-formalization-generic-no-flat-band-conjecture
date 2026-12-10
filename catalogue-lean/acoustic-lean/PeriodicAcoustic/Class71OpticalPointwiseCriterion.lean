import PeriodicAcoustic.Class71OpticalTorusSign
import PeriodicAcoustic.Class71OpticalLowerCosts
import PeriodicAcoustic.Class71OpticalFactors
import PeriodicAcoustic.Class71PointwiseOpticalCost

/-! The actual harmonic sign and the pointwise weighted slice budget
give the common strict high-energy window. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalStationary_axialSlice (a : C(Cell,ℝ)) (ha : AxiallyStationary a)
    (t : UnitAddCircle) (y : TransverseCell) :
    a (axialCirclePoint t y) = a (axialCirclePoint 0 y) := by
  obtain ⟨r,rfl⟩ := Quotient.exists_rep t
  have ht : axialCirclePoint (r : UnitAddCircle) y =
      axialCirclePoint 0 y + coordinateShift 0 r := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [axialCirclePoint,coordinateShift]
  rw [ht]
  exact ha _ _

private theorem opticalContinuous_le_mul_positive (a b : C(Cell,ℝ)) (hb : ∀ x, 0 < b x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, a x ≤ C*b x := by
  let f (x : Cell) := a x/b x
  have hfc : Continuous f := a.continuous.div b.continuous (fun x => (hb x).ne')
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  refine ⟨max 0 (f x),le_max_left _ _,fun y => ?_⟩
  exact (div_le_iff₀ (hb y)).mp ((hx (mem_univ y)).trans (le_max_right _ _))

def opticalWeightedCommutatorRows (bbar ρ₀ : C(Cell,ℝ))
    (hbbar : ∀ x, 0 < bbar x) (hρ₀ : ∀ x, 0 < ρ₀ x)
    (H : Fin 2 → Fin 2 → C(Cell,ℝ)) (J : CellL2 →L[ℂ] CellL2)
    (JG : formGraph 0 →L[ℂ] formGraph 0) (c : TransversePhase) (u : formGraph 0) :
    OpticalHorizontalRows :=
  let w := stationaryOpticalWeight bbar ρ₀ hρ₀
  let s := opticalSqrtProfile w
  let r := opticalInvProfile s
    (fun x => (Real.sqrt_pos.2 (stationaryOpticalWeight_pos bbar ρ₀ hbbar hρ₀ x)).ne')
  opticalHorizontalFactor (fun i j => r * H i j) (opticalHorizontalCommutator J JG c 0 u)

set_option maxHeartbeats 1100000 in
theorem exists_opticalPointwise_injective_highEnergy
    (b ρ₀ W : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (hGstat : ∀ i j, AxiallyStationary (opticalTransverseProfile G hGc i j))
    (H : Fin 2 → Fin 2 → C(Cell,ℝ))
    (hFact : ∀ j k, opticalTransverseProfile G hGc j k = ∑ i, H i j * H i k)
    (c : TransversePhase) (d γ K : ℝ) (hd : 0 ≤ d) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hB : BoundedField (stationaryField b (scaleTransverseTensor G (d^2)) c))
    (D : HarmonicAxialOpticalSignData b)
    (C : TransverseCell → ℝ)
    (hGap : d*K < 2*Real.pi*Real.sqrt γ)
    (Ca : ℝ) (hCa : 0 ≤ Ca)
    (hAxCost : ∀ u, |(inner ℂ (opticalAxialMomentum (opticalConjugatedSignGraph D.UG u))
      (realProfileMul b (opticalAxialMomentum u))).im| ≤
        Ca*opticalWeightedMass (opticalHarmonicTorusProfile b hb hbpos) (formGraphValue 0 u)) :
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
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ E ≥ E₀, ∀ β,
      Function.Injective (opticalMatchedGraphPencil b ρ₀ W G c β d (Real.sqrt (γ*E)) E hB) := by
  intro bbar B R hbar J JG X hBudget hSlice
  let V := formGraphValue 0
  let w := stationaryOpticalWeight bbar ρ₀ hρpos
  have hbarS : ContDiff ℝ ∞ (bbar ∘ torusProjection) := opticalHarmonicTorus_contDiff b hb hbpos
  have hbarStat : AxiallyStationary bbar := opticalHarmonicTorus_stationary b
  have hw := stationaryOpticalWeight_contDiff bbar ρ₀ hbarS hρs hρpos
  have hws := stationaryOpticalWeight_stationary bbar ρ₀ hbarStat hρstat hρpos
  have hwpos : ∀ x, 0 < w x := stationaryOpticalWeight_pos bbar ρ₀ hbar hρpos
  let s := opticalSqrtProfile w
  let r := opticalInvProfile s (fun x => (Real.sqrt_pos.2 (hwpos x)).ne')
  have hRs : r*s = 1 := opticalInvSqrtProfile_mul w hwpos
  have hSq : s*s = w := opticalSqrtProfile_sq w (fun x => (hwpos x).le)
  have hMass : w*ρ₀ = bbar := stationaryOpticalWeight_mul _ _ _
  have hLift : ∀ t y, bbar (axialCirclePoint t y) = B y := opticalStationary_axialSlice bbar hbarStat
  have hBpos (y : TransverseCell) : 0 < B y := hbar _
  have hRpos (y : TransverseCell) : 0 < R y := hρpos _
  have hC (y : TransverseCell) : (C y)^2/((B y/R y)*B y) ≤ K^2 := by
    exact ((opticalWeight_optimal_pointwise B R C hBpos hRpos y).2.2).trans_le (hBudget y)
  have hCom (β : TransversePhase) (u : formGraph 0) :
      ‖opticalHorizontalFactor (fun i j => r * H i j) (opticalHorizontalCommutator J JG c β u)‖ ≤
        K*Real.sqrt (opticalWeightedMass bbar (V u)) := by
    rw [show opticalHorizontalCommutator J JG c β u = opticalHorizontalCommutator J JG c 0 u
      from funext (opticalHorizontalComm_independent_phase J JG D.sign_matches_value c β 0 u)]
    exact opticalRows_norm_le_of_pointwiseSlices (X u) (V u) bbar B (fun y => B y/R y) C
      hLift hBpos K hK hC (hSlice u)
  obtain ⟨Cdiv,hCdiv,hDiv⟩ := opticalContinuous_le_mul_positive
    (horizontalWeightDivergence (opticalTransverseProfile G hGc) hG w hw) bbar hbar
  obtain ⟨CW,hCW,hW'⟩ := opticalContinuous_le_mul_positive (-(w*W)) bbar hbar
  have hW (x : Cell) : (-CW)*bbar x ≤ w x*W x := by
    have h := neg_le_neg (hW' x)
    simpa only [ContinuousMap.neg_apply,ContinuousMap.mul_apply,neg_mul,neg_neg] using h
  obtain ⟨Cp,hCp,hPot⟩ := exists_opticalScalarSignCost bbar W hbar J (fun f => (D.sign_norm f).le)
  let E₀ := ((d*K*Real.sqrt (d^2*Cdiv/2+CW)+(Ca+Cp)+1)/(2*Real.pi*Real.sqrt γ-d*K))^2
  refine ⟨E₀,sq_nonneg _,fun E hE β => ?_⟩
  exact opticalMatchedGraphPencil_injective_of_sign_bounds b ρ₀ W bbar w r s G hGc hGsym hG hGstat
    H hFact hw hws hMass hSq hRs (fun x => (hbpos x).le) hbar (fun x => (hwpos x).le)
    Cdiv CW K Ca Cp hCdiv hCW hK hCa hCp hDiv hW c β d γ E hd hγ hB J JG D.sign_isSymmetric
    D.sign_matches_value (D.sign_commutes_stationary ρ₀ hρstat)
    (fun i j => D.sign_commutes_stationary _ (hGstat i j)) (D.sign_axialSupply hb hbpos)
    hAxCost (fun u => by rw [D.sign_matches_value]; exact hPot (V u)) (hCom β) hGap hE

end PeriodicAcoustic.Class71

