import PeriodicAcoustic.Class38ConstantPhasePanel
import PeriodicAcoustic.Class38ConstantTraceTails
import PeriodicAcoustic.Class38BridgeResidual
import PeriodicAcoustic.Class38ZeroSectorSchur
import PeriodicAcoustic.Class38DegreeTwoOuterReference
import PeriodicAcoustic.Class37AxialDegreeShear
import PeriodicAcoustic.Class37CentralPanelGap

/-! The degree-two large-displacement criterion at fixed constant transverse
conductivity. The height and shell width are independent of the energy and
of all transverse derivatives of the axial profile. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- With the transverse matrix, axial floor and cap fixed, sufficiently
small reciprocal displacement sum of the second harmonic excludes every
flat energy. The transverse Fourier supports of the axial mean and first
harmonic are unrestricted. -/
theorem stationaryField_noFlat_degreeTwo_of_constantTransverse_largeDisplacement
    {a A m : ℝ} (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM : ∀ z : Fin 2 → ℝ, m*(z 0^2+z 1^2) ≤ transverseQuadratic M z) :
    ∃ δ > 0, ∀ (α : Cell → ℝ) (c : TransversePhase) (S : Finset TransverseIndex),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree 2 α →
      (∀ q ∉ S, mFourierCoeff (fun y => axialSliceFourierCoeff α y 2) q = 0) →
      (∀ q ∈ S, transverseEdgeDisplacement c 2 q ≠ 0) →
      (∑ q ∈ S, (transverseEdgeLength (transverseEdgeDisplacement c 2 q))⁻¹) ≤ δ →
      ∀ E, ¬ Flat (stationaryField α (fun _ => M) c) E := by
  classical
  have hApos : 0 < A := ha.trans_le haA
  let μ := Real.pi*a*Real.sqrt (a/A)
  have hμ : 0 < μ := mul_pos (mul_pos Real.pi_pos ha) (Real.sqrt_pos_of_pos (div_pos ha hApos))
  let κ₁ := μ/4
  have hκ₁ : 0 < κ₁ := div_pos hμ (by norm_num)
  let A₁ := 22*Real.pi*A
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  obtain ⟨g,hg,hPanel⟩ := exists_constantTransverse_degreeTwo_phasePanel_uniform_gap M hMsym hm hM
  obtain ⟨τ,hτ,hτ₁,hsize⟩ := exists_zeroAxialSchur_small_height hApos.le hA₁ hg hκ₁
  let ρ : ℝ := (τ*μ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (mul_pos hτ hμ)
  let B : ℝ := ((2*Real.pi)^2+1)*A
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  let H₀ := 2*(1+degreeTwoAxialRowCap A*ρ)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀,degreeTwoAxialRowCap]; positivity
  obtain ⟨L,hL,hResidual⟩ := exists_shell_width_for_bridge_residual (H := CellL2) hρ hB₀ hH₀
  obtain ⟨δ,hδ,hphase⟩ := hPanel L hL.le
  refine ⟨δ,hδ,fun α c S hs hfloor hcap hdegree hα₂ hdisp hsum E => ?_⟩
  obtain ⟨b,_,hcenter,havoid⟩ := hphase E c S hdisp hsum
  let G : TransverseCell → Fin 2 → Fin 2 → ℝ := fun _ => M
  have hG (i j : Fin 2) : Continuous (fun y => G y i j) := continuous_const
  have hGsym (y : TransverseCell) (i j : Fin 2) : G y i j = G y j i := hMsym i j
  have hGpos (y : TransverseCell) (z : Fin 2 → ℝ) (hz : z ≠ 0) :
      0 < ∑ i, ∑ j, G y i j*(z i*z j) := constantTransverse_pointwisePositive M hm hM y z hz
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let hB := transverseReferenceBounded G hG c
  let s : ℂ := (τ : ℂ)*Complex.I
  have hsn : ‖s‖ = τ := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ.le]
  have hneg : ‖-s‖ ≤ 1 := by rw [norm_neg,hsn]; exact hτ₁
  have habs (x : Cell) : |α x| ≤ A := by
    rw [abs_of_nonneg (ha.le.trans (hfloor x))]
    exact hcap x
  have hcapL2 := axialProfileMultiplier_opNorm_le_cap α hα hApos.le habs
  let K := degreeTwoAxialBridge α hα τ
  let P := degreeTwoAxialBridgeTrace
  let χ := constantDegreeTwoBridgeShellProjection M E L b c
  have hK : ‖K‖ ≤ B := (degreeTwoAxialBridge_opNorm_le α hα τ).trans
    (mul_le_mul (by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ₁)]) hcapL2 (norm_nonneg _) (by positivity))
  obtain ⟨R,R',hR,hRR',hrow,hrow',hweak⟩ :=
    exists_degreeTwoOuterReference α hα ha hfloor hcap hdegree G hG hGsym hGpos b c hA hB E hτ
  have hright := constantDegreeTwoBridge_rightTail_opNorm_le α hα hdegree M hMsym b c hA hB E s
    (by rw [hsn]; exact hτ₁) hApos.le hcapL2 hρ.le hL R hrow
  have hright' := constantDegreeTwoBridge_rightTail_opNorm_le α hα hdegree M hMsym b c hA hB E (-s)
    hneg hApos.le hcapL2 hρ.le hL R'
    (by simpa only [HasOuterReferenceRows, s, Complex.ofReal_neg, neg_mul] using hrow')
  have hleft := constantDegreeTwoBridge_leftTail_of_adjoint M E L b c R R' hRR' hright'
  have hχK := constantDegreeTwoBridge_shellCompression_eq_zero α hα τ M E L b c S hα₂ havoid
  have hOuter := hResidual R K P χ hR hK degreeTwoAxialBridgeTrace_norm_le
    (constantDegreeTwoBridgeShellProjection_norm_le M E L b c)
    (degreeTwoAxialBridge_trace_comp α hα τ) hχK hleft hright
  have hden : κ₁*τ*(4*ρ) = 1 := by
    dsimp only [κ₁,ρ]
    field_simp [hμ.ne',hτ.ne']
  have hκ : 0 < κ₁*τ := mul_pos hκ₁ hτ
  apply stationaryField_not_flat_of_degreeTwo_outer_residual α hs ha hfloor hcap hdegree
    G hG hGsym hGpos b c E hτ.le hκ hsize hcenter
  dsimp only
  intro y hy f hyf
  calc
    _ ≤ (κ₁*τ)*(4*ρ*‖f‖) := mul_le_mul_of_nonneg_left (hOuter _ _ (hweak f y hy hyf)) hκ.le
    _ = _ := by rw [← mul_assoc,hden,one_mul]

/-- The Fourier restriction is measured after the periodic shear. The
coefficient bounds and axial degree hold in both coordinate systems. -/
theorem closedSlopeField_noFlat_degreeTwo_of_constantTransverse_largeDisplacement
    {a A m : ℝ} (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hMsym : ∀ i j, M i j = M j i)
    (hM : ∀ z : Fin 2 → ℝ, m*(z 0^2+z 1^2) ≤ transverseQuadratic M z) :
    ∃ δ > 0, ∀ (α ψ : Cell → ℝ) (c : TransversePhase) (S : Finset TransverseIndex),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree 2 α →
      (∀ q ∉ S, mFourierCoeff (fun y => axialSliceFourierCoeff (transportedAxialProfile α ψ) y 2) q = 0) →
      (∀ q ∈ S, transverseEdgeDisplacement c 2 q ≠ 0) →
      (∑ q ∈ S, (transverseEdgeLength (transverseEdgeDisplacement c 2 q))⁻¹) ≤ δ →
      ∀ E, ¬ Flat (closedSlopeField α (fun _ => M) c ψ) E := by
  obtain ⟨δ,hδ,h⟩ := stationaryField_noFlat_degreeTwo_of_constantTransverse_largeDisplacement
    ha haA hm M hMsym hM
  refine ⟨δ,hδ,fun α ψ c S hs hp hψ hfloor hcap hd hα₂ hdisp hsum E hflat => ?_⟩
  let β := transportedAxialProfile α ψ
  have hβfloor (x : Cell) : a ≤ β x := hfloor (displacementMap (shearDisplacement ψ) x)
  have hβcap (x : Cell) : β x ≤ A := hcap (displacementMap (shearDisplacement ψ) x)
  apply h β c S (transportedAxialProfile_periodicSmooth α ψ hs hψ) hβfloor hβcap
    (transportedAxialProfile_degree hs hp hψ hd) hα₂ hdisp hsum E
  exact fun k => (closedSlopeField_present_iff α (fun _ => M) c hp hψ k E).mp (hflat k)

end PeriodicAcoustic.Class38
