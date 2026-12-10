import PeriodicAcoustic.Class38FiniteBridgeEquation
import PeriodicAcoustic.Class38FiniteDegreeBudget
import PeriodicAcoustic.Class38BridgeResidual
import PeriodicAcoustic.Class38ZeroSectorSchur

/-! Uniform finite-degree absorption of the off-block axial bridge, followed
by the transverse zero-sector Schur step. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class36 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The finite physical trace contains both endpoints of every reference
bridge edge. -/
theorem finiteReferenceBridge_trace_comp (α : Cell → ℝ) (hα : Continuous α) (s : ℂ) (N M : ℕ) :
    let P := finiteAxialTrace (finiteReferenceTraceRows (N+M))
    let K := finiteAxialBridge α hα s (finiteReferenceEdges N M)
    P.comp (K.comp P) = K := by
  dsimp only
  apply finiteAxialBridge_localized
  intro e he
  obtain ⟨hsource,htarget⟩ := (mem_finiteReferenceEdges.mp he).1
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,finiteAxialTrace_axialL2Projection,ite_eq_left htarget]
  · apply ContinuousLinearMap.ext
    intro f
    rw [ContinuousLinearMap.comp_apply,axialL2Projection_finiteAxialTrace,ite_eq_left hsource]

/-- At fixed axial degree, ellipticity floor, coefficient cap and zero-sector
gap, one height, shell radius and bridge compression tolerance work at every
energy. The shell may be represented by any contraction with the stated
right and left resolvent tails. -/
theorem exists_finiteDegree_noFlat_criterion (M : ℕ) {a A g : ℝ}
    (ha : 0 < a) (haA : a ≤ A) (hg : 0 < g) :
    let N := M/2
    let J := N+M
    let rows := finiteReferenceTraceRows J
    let D := finiteReferenceEdges N M
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∃ L : ℝ, 0 < L ∧ ∃ σ : ℝ, 0 < σ ∧
      ∀ (α : Cell → ℝ) (hs : SmoothPeriodicScalar (fun x => (α x : ℂ)))
        (_hfloor : ∀ x, a ≤ α x) (_hcap : ∀ x, α x ≤ A) (_hdegree : AxialProfileDegree M α)
        (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
        (hG : ∀ i j, Continuous fun y => G y i j) (_hGsym : ∀ y i j, G y i j = G y j i)
        (_hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
        (b c : TransversePhase) (E : ℝ) (χ : CellL2 →L[ℂ] CellL2),
        ‖χ‖ ≤ 1 → CentralReferenceWeakGap G hG 0 b c E g →
        (let hα : Continuous α := Complex.continuous_re.comp hs.continuous
         ‖χ.comp ((finiteAxialBridge α hα ((τ : ℂ)*Complex.I) D).comp χ)‖ ≤ σ) →
        (let hα : Continuous α := Complex.continuous_re.comp hs.continuous
         let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
         let T := complexFormPencil (stationaryField α G c) hA E
           (alignedShift (linkedPhase b c 0) (linkedDirection c) ((τ : ℂ)*Complex.I))
         let U := complexFormPencil (stationaryField α G c) hA E
           (alignedShift (linkedPhase b c 0) (linkedDirection c) (((-τ : ℝ) : ℂ)*Complex.I))
         let ρ := (τ*(2*Real.pi*a))⁻¹
         let H₀ := Real.sqrt (rows.card : ℝ)*(1+finiteAxialRowCap J M A*ρ)
         ∀ (R R' : CellL2 →L[ℂ] CellL2), R.adjoint = R' →
           HasFiniteAxialReferenceRows rows T R ρ → HasFiniteAxialReferenceRows rows U R' ρ →
           ‖(1-χ).comp ((finiteAxialTrace rows).comp R)‖ ≤ H₀/L ∧
             ‖(R.comp (finiteAxialTrace rows)).comp (1-χ)‖ ≤ H₀/L) →
        ¬ Flat (stationaryField α G c) E := by
  dsimp only
  let N := M/2
  let J := N+M
  let rows := finiteReferenceTraceRows J
  let D := finiteReferenceEdges N M
  have hApos := ha.trans_le haA
  let μ := 2*Real.pi*a
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let κ₁ := μ/4
  have hκ₁ : 0 < κ₁ := div_pos hμ (by norm_num)
  let A₁ := finiteDegreeAxialMomentumBudget M A
  have hA₁ : 0 ≤ A₁ := finiteDegreeAxialMomentumBudget_nonneg M hApos.le
  obtain ⟨τ,hτ,hτ₁,hsize⟩ := exists_zeroAxialSchur_small_height hApos.le hA₁ hg hκ₁
  let ρ := (τ*(2*Real.pi*a))⁻¹
  have hρ : 0 < ρ := inv_pos.mpr (mul_pos hτ hμ)
  let B := (D.card : ℝ)*((2*Real.pi*J+1)^2*A)
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  let H₀ := Real.sqrt (rows.card : ℝ)*(1+finiteAxialRowCap J M A*ρ)
  have hcap₀ := finiteAxialRowCap_nonneg J M hApos.le
  have hH₀ : 0 ≤ H₀ := by dsimp only [H₀]; positivity
  obtain ⟨L,hL,σ,hσ,hResidual⟩ :=
    exists_shell_width_and_compression_for_bridge_residual (H := CellL2) hρ hB₀ hH₀
  refine ⟨τ,hτ,hτ₁,L,hL,σ,hσ,fun α hs hfloor hcap hdegree G hG hGsym hGpos b c E χ hχ hcenter hχK hTails => ?_⟩
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let hB := transverseReferenceBounded G hG c
  let s : ℂ := (τ : ℂ)*Complex.I
  let K := finiteAxialBridge α hα s D
  let P := finiteAxialTrace rows
  have hsτ : ‖s‖ = τ := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ.le]
  have hs₁ : ‖s‖ ≤ 1 := hsτ.trans_le hτ₁
  have habs (x : Cell) : |α x| ≤ A := by
    rw [abs_of_nonneg (ha.le.trans (hfloor x))]
    exact hcap x
  have hcapL2 := axialProfileMultiplier_opNorm_le_cap α hα hApos.le habs
  have hD (e : ℤ × ℤ) (he : e ∈ D) : |e.1| ≤ (J : ℤ) ∧ |e.2| ≤ (J : ℤ) := by
    obtain ⟨h₁,h₂⟩ := (mem_finiteReferenceEdges.mp he).1
    exact ⟨(mem_finiteReferenceTraceRows.mp h₁).2,(mem_finiteReferenceTraceRows.mp h₂).2⟩
  have hK : ‖K‖ ≤ B := by
    refine (finiteAxialBridge_opNorm_le α hα s D hD hApos.le hcapL2).trans ?_
    dsimp only [B]
    gcongr
  have hPK : P.comp (K.comp P) = K := finiteReferenceBridge_trace_comp α hα s N M
  have hMN : M < 2*(N+1) := by dsimp only [N]; omega
  obtain ⟨R,R',hR,hRR',hrow,hrow',hweak⟩ :=
    exists_stationaryFiniteReference_bridge_residual α hα ha hfloor hdegree hMN
      G hG hGsym hGpos b c hA hB E hτ
  obtain ⟨hright,hleft⟩ := hTails R R' hRR' hrow hrow'
  have hOuter := hResidual R K P χ hR hK (finiteAxialTrace_norm_le rows) hχ hPK hχK hleft hright
  have hden : κ₁*τ*(4*ρ) = 1 := by
    dsimp only [κ₁,ρ]
    field_simp [hμ.ne',hτ.ne']
    rfl
  have hκ : 0 < κ₁*τ := mul_pos hκ₁ hτ
  have hDer := axialScalarMomentum_norm_le_of_finiteDegree α hs hApos.le habs hdegree
  apply stationaryField_not_flat_of_zeroSector_outer_residual α hs ha hfloor hcap hA₁ hDer
    G hG hGsym hGpos b c E hτ.le hκ hsize hcenter
  dsimp only
  intro u hu f hf
  calc
    _ ≤ (κ₁*τ)*(4*ρ*‖f‖) := mul_le_mul_of_nonneg_left (hOuter _ _ (hweak f u hu hf)) hκ.le
    _ = _ := by rw [← mul_assoc,hden,one_mul]

end PeriodicAcoustic.Class38
