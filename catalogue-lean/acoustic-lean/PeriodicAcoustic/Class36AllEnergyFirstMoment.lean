import PeriodicAcoustic.Class36ZeroAxialSchur
import PeriodicAcoustic.Class36PerturbationBudget
import PeriodicAcoustic.Class36OuterFirstMomentBudget
import PeriodicAcoustic.Class36SliceEnvelope
import PeriodicAcoustic.Class35ShearHarmonic
import PeriodicAcoustic.Class37LayeredNoFlat

/-! The uniform first-moment neighborhood at the original transverse
strength. The imaginary height precedes the perturbation allowance. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class36

open Class31 Class35 Class43 Class37

attribute [local instance] circleHaarMeasureSpace

private theorem complexFormPencil_field_eq {A₁ A₂ : Field} (h : A₁ = A₂)
    (h₁ : BoundedField A₁) (h₂ : BoundedField A₂) (E : ℝ) (z : Fin 3 → ℂ) :
    complexFormPencil A₁ h₁ E z = complexFormPencil A₂ h₂ E z := by
  subst A₂
  rfl

private theorem firstHarmonicProfile_floor
    (a : TransverseCell → ℝ) (β : TransverseCell → ℂ) {d : ℝ}
    (h : ∀ y, d ≤ a y-2*‖β y‖) (x : Cell) : d ≤ firstHarmonicProfile a β x := by
  have hN : ‖fourier (1 : ℤ) (x 0)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hre : |(β (transversePoint x)*fourier 1 (x 0)).re| ≤ ‖β (transversePoint x)‖ := by
    simpa only [norm_mul,hN,mul_one] using Complex.abs_re_le_norm (β (transversePoint x)*fourier 1 (x 0))
  unfold firstHarmonicProfile
  linarith only [h (transversePoint x),(neg_le_abs _).trans hre]

private theorem closedSlopeFirstHarmonic_allEnergy_small_sliceMoment_of_covariance
    (hshear : ∀ (r : Cell → ℝ), Continuous r → ∀ {ψ : Cell → ℝ}, TransverseFunction ψ →
      ∀ (y : TransverseCell) (j : ℤ),
        ‖axialSliceFourierCoeff (transportedAxialProfile r ψ) y j‖ ≤ ‖axialSliceFourierCoeff r y j‖)
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile a β x : ℂ)))
    (hcontrast : ∀ y, 2*‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    {g : ℝ} (hg : 0 < g)
    (hcenter : ∀ (c : Fin 2 → ℝ) (E : ℝ), ∃ b, CentralReferenceWeakGap G hG 0 b c E g) :
    ∃ δ > 0, ∀ (r : Cell → ℝ) (_hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (w : ℤ → ℝ),
      (∀ j, 0 ≤ w j) →
      Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j) →
      (∀ y j, ‖axialSliceFourierCoeff r y j‖ ≤ w j) →
      (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ≤ δ →
      ∀ (c : Fin 2 → ℝ) (ψ : Cell → ℝ), TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
        ∀ E : ℝ, ¬ Flat (closedSlopeField (fun x => firstHarmonicProfile a β x+r x) G c ψ) E := by
  have hGap : Continuous (fun y => a y-2*‖β y‖) := ha.sub (hβ.norm.const_mul 2)
  obtain ⟨y₀,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set TransverseCell).Nonempty) hGap.continuousOn
  let d := a y₀-2*‖β y₀‖
  have hd : 0 < d := sub_pos.mpr (hcontrast y₀)
  have hfloor (y : TransverseCell) : d ≤ a y-2*‖β y‖ := hmin (mem_univ y)
  obtain ⟨A₀,A₁,hA₀,hA₁,hB⟩ := exists_uniform_budgets_of_small_axialSlice_firstMoment
    (firstHarmonicProfile a β) hbase hd (firstHarmonicProfile_floor a β hfloor)
  let κ₁ := 2*Real.pi*d
  have hκ₁ : 0 < κ₁ := by dsimp only [κ₁]; positivity
  obtain ⟨τ,hτ,hτ₁,hSmall⟩ := exists_zeroAxialSchur_small_height hA₀ hA₁ hg hκ₁
  let K := 2*τ+Real.pi+1/(4*Real.pi)
  have hK : 0 < K := by dsimp only [K]; positivity
  let δ := min (min 1 (d/2)) (d*τ/K)
  have hδ : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (div_pos (mul_pos hd hτ) hK)
  refine ⟨δ,hδ,fun r hr w hw hM hCoeff hδr c ψ hp hψ => ?_⟩
  let α : Cell → ℝ := fun x => firstHarmonicProfile a β x+r x
  obtain ⟨hα,hαpos,hα₀,hα₁⟩ := hB r hr w hw hM hCoeff (hδr.trans (min_le_left _ _))
  have hκ : 0 < κ₁*τ := mul_pos hκ₁ hτ
  apply closedSlopeField_allEnergy_of_zeroAxialSchur α hα hαpos hA₀ hA₁ hα₀ hα₁ G hG hGsym hGpos
    c hp hψ hτ.le hκ hSmall (hcenter c)
  intro b E u hu
  let β' := transportedFirstHarmonicCoefficient ψ β
  let r' := transportedAxialProfile r ψ
  have hβ' := transportedFirstHarmonicCoefficient_continuous_of_smooth hψ hβ
  have hr' := transportedAxialProfile_continuous r ψ hr hψ
  have hR : Continuous r := Complex.continuous_re.comp hr.continuous
  have hCoeff' (y : TransverseCell) (j : ℤ) : ‖axialSliceFourierCoeff r' y j‖ ≤ w j :=
    (hshear r hR hp y j).trans (hCoeff y j)
  have hLag (i j : ℤ) {f q : CellL2} (hf : AxialL2SupportedOn ({i} : Set ℤ) f)
      (hq : AxialL2SupportedOn ({j} : Set ℤ) q) :
      ‖inner ℂ f (axialProfileMultiplier r' hr' q)‖ ≤ w (i-j)*‖f‖*‖q‖ :=
    axialProfileMultiplier_inner_le_axialSliceEnvelope r' hr' w hCoeff' hf hq
  have hMoment : Summable (fun j : ℤ => (1+|(j : ℝ)|)*w j) := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hM
  have hδr' : (∑' j : ℤ, (1+|(j : ℝ)|)*w j) ≤ δ := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using hδr
  have hLoss : axialFirstHarmonicPerturbationBudget τ w ≤ d*τ := calc
    _ ≤ K*(∑' j : ℤ, (1+|(j : ℝ)|)*w j) := axialFirstHarmonicPerturbationBudget_le w hw hMoment hτ.le
    _ ≤ K*(d*τ/K) := mul_le_mul_of_nonneg_left (hδr'.trans (min_le_right _ _)) hK.le
    _ = _ := by field_simp [hK.ne']
  have hFloor' (y : TransverseCell) : d ≤ a y-2*‖β' y‖ := by
    simpa only [β',transportedFirstHarmonicCoefficient_norm] using hfloor y
  let A := stationaryField (fun x => firstHarmonicProfile a β' x+r' x) G c
  let hA : BoundedField A :=
    continuous_boundedField (stationaryField_continuous _ G c ((firstHarmonicProfile_continuous ha hβ').add hr') hG)
  have hBase : transportedAxialProfile (firstHarmonicProfile a β) ψ = firstHarmonicProfile a β' :=
    transportedAxialProfile_firstHarmonicProfile hp a β
  have hTrans : transportedAxialProfile α ψ = fun x => firstHarmonicProfile a β' x+r' x := by
    funext x
    change transportedAxialProfile (firstHarmonicProfile a β) ψ x+r' x = _
    rw [hBase]
  let z := alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I)
  have hEq := complexFormPencil_field_eq (congrArg (fun p => stationaryField p G c) hTrans)
    (continuous_boundedField (stationaryField_continuous _ G c (transportedAxialProfile_continuous α ψ hα hψ) hG))
    hA E z
  change (κ₁*τ)*‖formGraphValue 0 u‖^2 ≤
    (inner ℂ (outerAxialSign u) (complexFormPencil
      (stationaryField (transportedAxialProfile α ψ) G c) _ E z u)).im
  rw [hEq]
  exact stationaryFirstHarmonic_perturbation_outerSign_physical_lower a ha β' hβ' hd.le hFloor'
    r' hr' w hw hMoment hLag G hGsym b c hA (transverseReferenceBounded G hG c) E hτ.le hτ₁ hLoss hu

/-- A single first-moment radius works at every real energy and for
every closed slope, at the original transverse strength. -/
def FirstHarmonicFirstMomentStability (a : TransverseCell → ℝ) (β : TransverseCell → ℂ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∃ δ > 0, ∀ (r : Cell → ℝ) (_hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (w : ℤ → ℝ),
    (∀ j, 0 ≤ w j) →
    Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j) →
    (∀ y j, ‖axialSliceFourierCoeff r y j‖ ≤ w j) →
    (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ≤ δ →
    ∀ (c : Fin 2 → ℝ) (ψ : Cell → ℝ), TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      ∀ E : ℝ, ¬ Flat (closedSlopeField (fun x => firstHarmonicProfile a β x+r x) G c ψ) E

/-- All-energy first-moment stability from a common unscaled
zero-sector central gap. -/
theorem closedSlopeFirstHarmonic_allEnergy_small_firstMoment
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile a β x : ℂ)))
    (hcontrast : ∀ y, 2*‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    {g : ℝ} (hg : 0 < g)
    (hcenter : ∀ (c : Fin 2 → ℝ) (E : ℝ), ∃ b, CentralReferenceWeakGap G hG 0 b c E g) :
    FirstHarmonicFirstMomentStability a β G :=
  closedSlopeFirstHarmonic_allEnergy_small_sliceMoment_of_covariance
    (fun r _ _ hp y j => (transportedAxialProfile_axialSliceFourierCoeff_norm r hp y j).le)
    a ha β hβ hbase hcontrast G hG hGsym hGpos hg hcenter

/-- A common open transverse omission radius implies the required
closed-window central gap at half that radius. -/
theorem closedSlopeFirstHarmonic_allEnergy_small_firstMoment_of_gap
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile a β x : ℂ)))
    (hcontrast : ∀ y, 2*‖β y‖ < a y)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j))
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (v : Fin 2 → ℝ), v ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(v i*v j))
    {g : ℝ} (hg : 0 < g)
    (hgap : ∀ E : ℝ, ∃ b, ∀ F : ℝ, |F-E| < g → ¬ TransverseWeakPresent G b F) :
    FirstHarmonicFirstMomentStability a β G := by
  have hg' : 0 < g/2 := by positivity
  apply closedSlopeFirstHarmonic_allEnergy_small_firstMoment a ha β hβ hbase hcontrast G hG hGsym hGpos hg'
  intro c E
  obtain ⟨b,hb⟩ := hgap E
  refine ⟨b,centralReferenceWeakGap_of_transverse_omission G hG hGsym hGpos 0 b c E hg'
    (transverseReferenceBounded G hG c) (fun r hr F hF => ?_)⟩
  have hr0 : r = 0 := by simpa using hr
  have hAb : |F-E| < g := by
    apply abs_lt.mpr
    exact ⟨by linarith only [hF.1,hg],by linarith only [hF.2,hg]⟩
  have hz : shiftedTransversePhase b c r = b := by
    rw [hr0]
    funext j
    simp [shiftedTransversePhase]
  rw [hz]
  exact hb F hAb

theorem closedSlopeFirstHarmonic_allEnergy_small_firstMoment_constant
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile a β x : ℂ)))
    (hcontrast : ∀ y, 2*‖β y‖ < a y)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    {m : ℝ} (hm : 0 < m) (hell : ∀ x : TransversePhase, m*(x 0^2+x 1^2) ≤ transverseQuadratic M x) :
    FirstHarmonicFirstMomentStability a β (fun _ => M) := by
  have hdet := (transverseQuadratic_floor_diagonal_det_pos M hMsym hm hell).2
  apply closedSlopeFirstHarmonic_allEnergy_small_firstMoment a ha β hβ hbase hcontrast (fun _ => M)
    (fun _ _ => continuous_const) (fun _ => hMsym) (constantTransverse_pointwisePositive M hm hell)
    (constantTransverseCentralRadius_pos 0 M hdet)
  intro c E
  obtain ⟨b,_,hb⟩ := exists_constantTransverse_centralReferenceWeakGap 0 M hMsym hm hell c E
  exact ⟨b,hb⟩

theorem closedSlopeFirstHarmonic_allEnergy_small_firstMoment_layered
    (a : TransverseCell → ℝ) (ha : Continuous a) (β : TransverseCell → ℂ) (hβ : Continuous β)
    (hbase : SmoothPeriodicScalar (fun x => (firstHarmonicProfile a β x : ℂ)))
    (hcontrast : ∀ y, 2*‖β y‖ < a y)
    (B J F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hJ : ContDiff ℝ ∞ (fun t : ℝ => J (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hFpos : ∀ z, 0 < F z) (hApos : ∀ z, 0 < layeredPerpendicularConductivity B J F z) :
    FirstHarmonicFirstMomentStability a β (layeredTransverseMatrix B J F) := by
  have hcont (f : UnitAddCircle → ℝ) (hf : ContDiff ℝ ∞ (fun t : ℝ => f (t : UnitAddCircle))) :
      Continuous f := QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf.continuous
  obtain ⟨_,γ,hγ,hgap⟩ := layeredTransverseMatrix_uniformThinBand_and_centralGap B J F hB hJ hF hFpos hApos
  apply closedSlopeFirstHarmonic_allEnergy_small_firstMoment a ha β hβ hbase hcontrast (layeredTransverseMatrix B J F)
    (layeredTransverseMatrix_continuous B J F (hcont B hB) (hcont J hJ) (hcont F hF))
    (layeredTransverseMatrix_symmetric B J F) (layeredTransverseMatrix_positive B J F hFpos hApos) hγ
  intro c E
  obtain ⟨b,_,hb⟩ := hgap 0 c E
  exact ⟨b,by simpa only [Nat.cast_zero,zero_add,one_pow,div_one] using hb⟩

/-- Use the actual transverse supremum of each axial Fourier
coefficient as the envelope in the first-moment allowance. -/
theorem FirstHarmonicFirstMomentStability.axialSliceEnvelope
    {a : TransverseCell → ℝ} {β : TransverseCell → ℂ} {G : TransverseCell → Fin 2 → Fin 2 → ℝ}
    (h : FirstHarmonicFirstMomentStability a β G) :
    ∃ δ > 0, ∀ (r : Cell → ℝ) (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))),
      let w := Class37.axialSliceEnvelope r (Complex.continuous_re.comp hr.continuous)
      Summable (fun j : ℤ => (1+(j.natAbs : ℝ))*w j) →
      (∑' j : ℤ, (1+(j.natAbs : ℝ))*w j) ≤ δ →
      ∀ (c : Fin 2 → ℝ) (ψ : Cell → ℝ), TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
        ∀ E : ℝ, ¬ Flat (closedSlopeField (fun x => firstHarmonicProfile a β x+r x) G c ψ) E := by
  obtain ⟨δ,hδ,hN⟩ := h
  refine ⟨δ,hδ,fun r hr hsum => ?_⟩
  let w := Class37.axialSliceEnvelope r (Complex.continuous_re.comp hr.continuous)
  exact hN r hr w (axialSliceEnvelope_nonneg r _) hsum (axialSliceFourierCoeff_norm_le_envelope r _)

/-- On a finite axial support band the allowance is the ordinary
finite sum of transverse supremum norms, weighted by the axial degree. -/
theorem FirstHarmonicFirstMomentStability.finiteAxialDegree
    {a : TransverseCell → ℝ} {β : TransverseCell → ℂ} {G : TransverseCell → Fin 2 → Fin 2 → ℝ}
    (h : FirstHarmonicFirstMomentStability a β G) :
    ∃ δ > 0, ∀ (r : Cell → ℝ) (hr : SmoothPeriodicScalar (fun x => (r x : ℂ))) (M : ℕ),
      AxialProfileDegree M r →
      (∑ j ∈ Finset.Icc (-(M : ℤ)) M, (1+(j.natAbs : ℝ))*
        Class37.axialSliceEnvelope r (Complex.continuous_re.comp hr.continuous) j) ≤ δ →
      ∀ (c : Fin 2 → ℝ) (ψ : Cell → ℝ), TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
        ∀ E : ℝ, ¬ Flat (closedSlopeField (fun x => firstHarmonicProfile a β x+r x) G c ψ) E := by
  obtain ⟨δ,hδ,hN⟩ := h
  refine ⟨δ,hδ,fun r hr M hDegree hSmall => ?_⟩
  have hc : Continuous r := Complex.continuous_re.comp hr.continuous
  let w := Class37.axialSliceEnvelope r hc
  let S := Finset.Icc (-(M : ℤ)) M
  have hz (j : ℤ) (hj : j ∉ S) : (1+(j.natAbs : ℝ))*w j = 0 := by
    have hJ : (M : ℤ) < |j| := lt_of_not_ge fun h => hj (Finset.mem_Icc.mpr (abs_le.mp h))
    have heq : (⟨fun y => axialSliceFourierCoeff r y j, axialSliceFourierCoeff_continuous r hc j⟩ :
        C(TransverseCell,ℂ)) = 0 := by
      ext y
      exact axialSliceFourierCoeff_eq_zero_of_degree hc hDegree y hJ
    change (1+(j.natAbs : ℝ))*‖(⟨_,axialSliceFourierCoeff_continuous r hc j⟩ : C(TransverseCell,ℂ))‖ = 0
    rw [heq,norm_zero,mul_zero]
  refine hN r hr w (axialSliceEnvelope_nonneg r hc) (summable_of_ne_finset_zero hz)
    (axialSliceFourierCoeff_norm_le_envelope r hc) ?_
  rw [tsum_eq_sum hz]
  exact hSmall

end PeriodicAcoustic.Class36
