import PeriodicAcoustic.Class38PaddedTraceTails
import PeriodicAcoustic.Class38BridgeResidual
import PeriodicAcoustic.Class38ZeroSectorSchur

/-! A fixed compression budget for the degree-two bridge on the two actual
transverse shells. The field-dependent problem is reduced to that single
bounded operator estimate and a transverse zero-sector gap. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- At fixed axial bounds `a,A` and zero-sector gap `g`, the imaginary height,
shell width and allowed compression are uniform in the energy and profile. -/
theorem exists_degreeTwo_paddedShell_noFlat_criterion {a A g : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hg : 0 < g) :
    ∃ τ > 0, τ ≤ 1 ∧ ∃ L > 0, ∃ σ > 0,
      ∀ (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
        (_hfloor : ∀ x, a ≤ α x) (_hcap : ∀ x, α x ≤ A) (_hdegree : AxialProfileDegree 2 α)
        (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
        (hG : ∀ i j, Continuous fun y => G y i j) (hGsym : ∀ y i j, G y i j = G y j i)
        (_hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
        (b c : TransversePhase) (E t : ℝ) (t₀ : ℝ) (ht₀ : 0 < t₀)
        (hell : RealElliptic (stationaryField (fun _ => t) G 0) t₀),
        CentralReferenceWeakGap G hG 0 b c E g →
        (let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym t ht₀ hell b c E L r).starProjection
         let χ := degreeTwoPaddedShellProjection (Q 1) (Q (-1))
         let hα : Continuous α := Complex.continuous_re.comp hs.continuous
         ‖χ.comp ((degreeTwoAxialBridge α hα τ).comp χ)‖ ≤ σ) →
        ¬ Flat (stationaryField α G c) E := by
  have hApos := ha.trans_le haA
  let μ := Real.pi*a*Real.sqrt (a/A)
  have hμ : 0 < μ := mul_pos (mul_pos Real.pi_pos ha) (Real.sqrt_pos_of_pos (div_pos ha hApos))
  let κ₁ := μ/4
  have hκ₁ : 0 < κ₁ := div_pos hμ (by norm_num)
  let A₁ := 22*Real.pi*A
  have hA₁ : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  obtain ⟨τ,hτ,hτ₁,hsize⟩ := exists_zeroAxialSchur_small_height hApos.le hA₁ hg hκ₁
  let ρ : ℝ := (τ*μ)⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (mul_pos hτ hμ)
  let B : ℝ := ((2*Real.pi)^2+1)*A
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  let H₀ := 2*(1+degreeTwoAxialRowCap A*ρ)
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀,degreeTwoAxialRowCap]; positivity
  obtain ⟨L,hL,σ,hσ,hResidual⟩ :=
    exists_shell_width_and_compression_for_bridge_residual (H := CellL2) hρ hB₀ hH₀
  refine ⟨τ,hτ,hτ₁,L,hL,σ,hσ,fun α hs hfloor hcap hdegree G hG hGsym hGpos b c E t t₀ ht₀ hell hcenter hχK => ?_⟩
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
  let W (r : ℤ) := paddedTransverseRowShell G hG hGsym t ht₀ hell b c E L r
  let Q (r : ℤ) := (W r).starProjection
  let χ := degreeTwoPaddedShellProjection (Q 1) (Q (-1))
  have hQNorm (r : ℤ) : ‖Q r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _
  have hQadj (r : ℤ) : (Q r).adjoint = Q r := isSelfAdjoint_starProjection _
  have hχAdj : χ.adjoint = χ := degreeTwoPaddedShellProjection_adjoint _ _ (hQadj 1) (hQadj (-1))
  have hK : ‖K‖ ≤ B := (degreeTwoAxialBridge_opNorm_le α hα τ).trans
    (mul_le_mul (by nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ₁)]) hcapL2 (norm_nonneg _) (by positivity))
  obtain ⟨R,R',hR,hRR',hrow,hrow',hweak⟩ :=
    exists_degreeTwoOuterReference α hα ha hfloor hcap hdegree G hG hGsym hGpos b c hA hB E hτ
  have hright := degreeTwoPaddedShell_rightTail_opNorm_le α hα hdegree G hG hGsym b c hA hB E s
    (by rw [hsn]; exact hτ₁) t ht₀ hell hApos.le hcapL2 hρ.le hL R hrow
  have hright' := degreeTwoPaddedShell_rightTail_opNorm_le α hα hdegree G hG hGsym b c hA hB E (-s)
    hneg t ht₀ hell hApos.le hcapL2 hρ.le hL R'
    (by simpa only [s, Complex.ofReal_neg, neg_mul] using hrow')
  have hleft := leftTraceTail_le_of_adjoint R R' P χ hRR' degreeTwoAxialBridgeTrace_adjoint hχAdj hright'
  have hOuter := hResidual R K P χ hR hK degreeTwoAxialBridgeTrace_norm_le
    (degreeTwoPaddedShellProjection_norm_le _ _ (hQNorm 1) (hQNorm (-1)))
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

end PeriodicAcoustic.Class38
