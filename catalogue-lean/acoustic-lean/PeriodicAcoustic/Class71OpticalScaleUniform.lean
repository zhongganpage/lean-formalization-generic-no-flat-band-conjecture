import PeriodicAcoustic.Class71OpticalNormCholeskyCriterion
import PeriodicAcoustic.Class71OpticalUniformScaleCosts
import PeriodicAcoustic.Class71OpticalScaleThreshold

/-! A compact interval of admissible transverse scales has a single
high-energy cutoff for the literal matched physical family. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem opticalStationaryField_scale_affine
    (b : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : TransversePhase) (d : ℝ) :
    stationaryField b (scaleTransverseTensor G (d^2)) c =
      affineField (stationaryField b (fun _ _ _ => 0) c) (stationaryField 0 G c) (d^2) := by
  funext x i j
  simp only [stationaryField,scaleTransverseTensor,affineField,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero,ite_self,Pi.zero_apply,zero_add]
  have h (l m : Fin 2) :
      horizontalLift c l i*(d^2*G (transversePoint x) l m)*horizontalLift c m j =
        d^2*(horizontalLift c l i*G (transversePoint x) l m*horizontalLift c m j) := by ring
  simp_rw [h,Finset.mul_sum]

private theorem opticalStationaryScale_smooth
    (b : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, ContDiff ℝ ∞ (fun z : Phase => G (transversePoint (torusProjection z)) i j))
    (c : TransversePhase) (i j : Fin 3) :
    SmoothPeriodicScalar (fun x => (stationaryField b G c x i j : ℂ)) := by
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
    exact (contDiff_const.mul (hG l m)).mul contDiff_const

private theorem optical_stationary_mass_slice (b : C(Cell,ℝ)) (hb : AxiallyStationary b)
    (t : UnitAddCircle) (y : TransverseCell) : b (axialCirclePoint t y) = b (axialCirclePoint 0 y) := by
  obtain ⟨r,rfl⟩ := Quotient.exists_rep t
  have ht : axialCirclePoint (r : UnitAddCircle) y = axialCirclePoint 0 y + coordinateShift 0 r := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [axialCirclePoint,coordinateShift]
  rw [ht]
  exact hb _ _

private theorem optical_divergenceCost_exists (a b : C(Cell,ℝ)) (hb : ∀ x, 0 < b x) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x, a x ≤ N*b x := by
  let f (x : Cell) := a x/b x
  have hfc : Continuous f := a.continuous.div b.continuous (fun x => (hb x).ne')
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set Cell).Nonempty)
    hfc.continuousOn
  exact ⟨max 0 (f x),le_max_left _ _,fun y =>
    (div_le_iff₀ (hb y)).mp ((hx (mem_univ y)).trans (le_max_right _ _))⟩

set_option maxHeartbeats 1900000 in
theorem exists_optical_physical_uniform_highEnergy_of_strict_margin
    (b ρ₀ : C(Cell,ℝ)) (hb : ContDiff ℝ ∞ (b ∘ torusProjection)) (hbpos : ∀ x, 0 < b x)
    (hρs : ContDiff ℝ ∞ (ρ₀ ∘ torusProjection)) (hρpos : ∀ x, 0 < ρ₀ x)
    (hρstat : AxiallyStationary ρ₀)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (hGc : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : Fin 2 → ℝ), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j * (z i*z j))
    (hG : ∀ i j, ContDiff ℝ ∞ (opticalTransverseProfile G hGc i j ∘ torusProjection))
    (c : TransversePhase) (dmax γ K : ℝ) (hγ : 0 < γ) (hK : 0 ≤ K)
    (hDensity : ∀ x, 0 < ρ₀ x-γ*b x) (D : HarmonicAxialOpticalSignData b)
    (hGap : dmax*K < 2*Real.pi*Real.sqrt γ) :
    let bbar := opticalHarmonicTorusProfile b hb hbpos
    let B (y : TransverseCell) := bbar (axialCirclePoint 0 y)
    let R (y : TransverseCell) := ρ₀ (axialCirclePoint 0 y)
    let C := opticalPointwiseSliceNorm (opticalHorizontalAxialCoefficient D c)
      (opticalHorizontalDensityCoefficient D c) (opticalSliceCholesky G hGc hGpos)
      (opticalHorizontalCoefficients_summable D c)
    (∀ y, (C y)^2*R y/(B y)^2 ≤ K^2) →
    ∃ E₀ : ℝ, 0 ≤ E₀ ∧ ∀ d, 0 < d → d ≤ dmax →
      NoFlatOn (opticalPhysicalField b ρ₀ G c d γ) (Ici E₀) := by
  intro bbar B R C hBudget
  let H := opticalStationaryCholesky G hGc hGpos
  let w := stationaryOpticalWeight bbar ρ₀ hρpos
  have hbar (x : Cell) : 0 < bbar x := opticalHarmonicTorus_pos b hb hbpos x
  have hbarStat : AxiallyStationary bbar := opticalHarmonicTorus_stationary b
  have hw := stationaryOpticalWeight_contDiff bbar ρ₀ (opticalHarmonicTorus_contDiff b hb hbpos) hρs hρpos
  have hws := stationaryOpticalWeight_stationary bbar ρ₀ hbarStat hρstat hρpos
  have hwpos : ∀ x, 0 < w x := stationaryOpticalWeight_pos bbar ρ₀ hbar hρpos
  let s := opticalSqrtProfile w
  let r := opticalInvProfile s (fun x => (Real.sqrt_pos.2 (hwpos x)).ne')
  have hRs : r*s = 1 := opticalInvSqrtProfile_mul w hwpos
  have hSq : s*s = w := opticalSqrtProfile_sq w (fun x => (hwpos x).le)
  have hMass : w*ρ₀ = bbar := stationaryOpticalWeight_mul _ _ _
  let J := opticalConjugatedSign D.U
  let JG := opticalConjugatedSignGraph D.UG
  let X := opticalWeightedCommutatorRows bbar ρ₀ hbar hρpos H J JG c
  have hLift : ∀ t y, bbar (axialCirclePoint t y) = B y :=
    optical_stationary_mass_slice bbar hbarStat
  have hC (y : TransverseCell) : (C y)^2/((B y/R y)*B y) ≤ K^2 :=
    ((opticalWeight_optimal_pointwise B R C (fun y => hbar _) (fun y => hρpos _) y).2.2).trans_le (hBudget y)
  have hCom (β : TransversePhase) (u : formGraph 0) :
      ‖opticalHorizontalFactor (fun i j => r * H i j) (opticalHorizontalCommutator J JG c β u)‖ ≤
        K*Real.sqrt (opticalWeightedMass bbar (formGraphValue 0 u)) := by
    rw [show opticalHorizontalCommutator J JG c β u = opticalHorizontalCommutator J JG c 0 u
      from funext (opticalHorizontalComm_independent_phase J JG D.sign_matches_value c β 0 u)]
    exact opticalRows_norm_le_of_pointwiseSlices (X u) (formGraphValue 0 u) bbar B (fun y => B y/R y) C
      hLift (fun y => hbar _) K hK hC
      (opticalWeightedCommutatorRows_slice_norm b bbar ρ₀ hbar hρpos hbarStat hρstat H
        (opticalSliceCholesky G hGc hGpos) (opticalStationaryCholesky_lift G hGc hGpos) D c
        (opticalHorizontalCoefficients_summable D c) u)
  obtain ⟨Ca,hCa,hAxCost⟩ := D.exists_axialQuadraticCost hb hbpos
  obtain ⟨Cdiv,hCdiv,hDiv⟩ := optical_divergenceCost_exists
    (horizontalWeightDivergence (opticalTransverseProfile G hGc) hG w hw) bbar hbar
  let ρ (x : Cell) := ρ₀ x-γ*b x
  let f (x : Cell) := Real.sqrt (ρ x)⁻¹
  have hfPos (x : Cell) : 0 < f x := Real.sqrt_pos.2 (inv_pos.mpr (hDensity x))
  have hρS : ContDiff ℝ ∞ (ρ ∘ torusProjection) := hρs.sub (contDiff_const.mul hb)
  have hf : SmoothPeriodicScalar (fun x => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((hρS.inv (fun x => (hDensity (torusProjection x)).ne')).sqrt
        (fun x => (inv_pos.mpr (hDensity (torusProjection x))).ne'))
  have hSqf (x : Cell) : f x^2 = (ρ x)⁻¹ := Real.sq_sqrt (inv_pos.mpr (hDensity x)).le
  have hGauge (x : Cell) : 1/f x^2 = ρ₀ x-γ*b x := by rw [hSqf,one_div,inv_inv]
  let B₀ := stationaryField b (fun _ _ _ => 0) c
  let B₁ := stationaryField 0 G c
  let Bd (d : ℝ) := stationaryField b (scaleTransverseTensor G (d^2)) c
  have hB₀s := opticalStationaryScale_smooth b hb (fun _ _ _ => 0) (fun _ _ => contDiff_const) c
  have hB₁s := opticalStationaryScale_smooth 0 contDiff_const G hG c
  have hBds (d : ℝ) := opticalStationaryScale_smooth b hb (scaleTransverseTensor G (d^2))
    (fun i j => contDiff_const.mul (hG i j)) c
  have hBaff (d : ℝ) (i j : Fin 3) :
      SmoothPeriodicScalar (fun x => (affineField B₀ B₁ (d^2) x i j : ℂ)) := by
    change ContDiff ℝ ∞ (fun z : Phase => ((B₀ (torusProjection z) i j + d^2*B₁ (torusProjection z) i j : ℝ) : ℂ))
    simp only [Complex.ofReal_add,Complex.ofReal_mul]
    exact (hB₀s i j).add (contDiff_const.mul (hB₁s i j))
  let W (d : ℝ) := opticalGaugeCorrection (Bd d) f (hBds d) hf hfPos
  let W₀ := opticalGaugeCorrection B₀ f hB₀s hf hfPos
  let W₁ := opticalGaugeCorrection B₁ f hB₁s hf hfPos
  have hW d : W d = W₀+d^2 • W₁ := by
    have hEq : W d = opticalGaugeCorrection (affineField B₀ B₁ (d^2)) f (hBaff d) hf hfPos := by
      ext x
      change -(∑ i, scalarMomentum i (scalarPhysicalFlux (Bd d) f i) x).re/f x =
        -(∑ i, scalarMomentum i (scalarPhysicalFlux (affineField B₀ B₁ (d^2)) f i) x).re/f x
      rw [show Bd d = affineField B₀ B₁ (d^2) from opticalStationaryField_scale_affine b G c d]
    exact hEq.trans (opticalGaugeCorrection_affine B₀ B₁ f (d^2) hB₀s hB₁s (hBaff d) hf hfPos)
  obtain ⟨CW,Cp,hCW,hCp,hWCosts⟩ := exists_opticalQuadraticScale_lowerCosts
    bbar w W₀ W₁ W hW hbar (fun x => (hwpos x).le) J (fun f => (D.sign_norm f).le) dmax
  let E₀ := ((dmax*K*Real.sqrt (dmax^2*Cdiv/2+CW)+(Ca+Cp)+1)/(2*Real.pi*Real.sqrt γ-dmax*K))^2
  refine ⟨E₀,sq_nonneg _,fun d hd hD => (noFlatOn_iff_not_flat _ _).mpr (fun E hE => ?_)⟩
  have hEd := (opticalScaleEnergyThreshold_sq_le d dmax K γ Cdiv CW Ca Cp hd.le hD hK hGap hCdiv hCa hCp).trans hE
  have hDgap : d*K < 2*Real.pi*Real.sqrt γ := (mul_le_mul_of_nonneg_right hD hK).trans_lt hGap
  have hGc' (i j : Fin 2) : Continuous (fun y => scaleTransverseTensor G (d^2) y i j) :=
    continuous_const.mul (hGc i j)
  have hBc := stationaryField_continuous b _ c b.continuous hGc'
  have hB : BoundedField (Bd d) := continuous_boundedField hBc
  have hI := opticalMatchedGraphPencil_injective_of_sign_bounds b ρ₀ (W d) bbar w r s G hGc hGsym
    hG (opticalTransverseProfile_stationary G hGc) H (opticalStationaryCholesky_factor G hGc hGsym hGpos)
    hw hws hMass hSq hRs (fun x => (hbpos x).le) hbar (fun x => (hwpos x).le)
    Cdiv CW K Ca Cp hCdiv hCW hK hCa hCp hDiv (hWCosts d hd.le hD).1 c 0 d γ E hd.le hγ hB J JG
    D.sign_isSymmetric D.sign_matches_value (D.sign_commutes_stationary ρ₀ hρstat)
    (fun i j => D.sign_commutes_stationary _ (opticalTransverseProfile_stationary G hGc i j))
    (D.sign_axialSupply hb hbpos) hAxCost
    (fun u => by rw [D.sign_matches_value]; exact (hWCosts d hd.le hD).2 (formGraphValue 0 u))
    (hCom 0) hDgap hEd
  let A := opticalPhysicalField b ρ₀ G c d γ
  have hAc := opticalPhysicalField_continuous b ρ₀ G hGc c d γ hDensity
  have hA := continuous_boundedField hAc
  have hScale (x : Cell) (i j : Fin 3) : A x i j = Bd d x i j*f x^2 := by
    change Bd d x i j/ρ x = Bd d x i j*f x^2
    rw [hSqf,div_eq_mul_inv]
  have hScaledPos (y : TransverseCell) (z : Fin 2 → ℝ) (hz : z ≠ 0) :
      0 < ∑ i, ∑ j, scaleTransverseTensor G (d^2) y i j*(z i*z j) := by
    have he (i j : Fin 2) : scaleTransverseTensor G (d^2) y i j*(z i*z j) =
        d^2*(G y i j*(z i*z j)) := by unfold scaleTransverseTensor; ring
    simp_rw [he,← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos hd) (hGpos y z hz)
  have hBpos : positiveField (Bd d) := stationaryField_positive b _ c hbpos hScaledPos
  have hApos : positiveField A := by
    intro x z hz
    simp_rw [hScale]
    have hForm (i j : Fin 3) : Bd d x i j*f x^2*(z i*z j) = f x^2*(Bd d x i j*(z i*z j)) := by ring
    simp_rw [hForm,← Finset.mul_sum]
    exact mul_pos (sq_pos_of_pos (hfPos x)) (hBpos x z hz)
  obtain ⟨e,he,hEll⟩ := (positiveField_iff_uniform hAc).mp hApos
  exact optical_physical_not_flat_of_matchedGraph A hA e he hEll b ρ₀ G hGsym c d γ hγ.le hB (hBds d)
    f hf hfPos hScale hGauge E ((sq_nonneg _).trans hE) 0 hI

end PeriodicAcoustic.Class71

