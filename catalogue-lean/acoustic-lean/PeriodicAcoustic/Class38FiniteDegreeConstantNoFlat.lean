import PeriodicAcoustic.Class38FiniteDegreeCriterion
import PeriodicAcoustic.Class38FiniteConstantBridge
import PeriodicAcoustic.Class38FiniteConstantTraceTails
import PeriodicAcoustic.Class37AxialDegreeShear

/-! The finite-degree constant-transverse large-displacement result.
The orientation of each axial hop and its Fourier support are measured
in the stationary coordinates. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff ComplexConjugate

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- The finite reciprocal budget counts a frequency separately on each
ordered edge that uses it. -/
theorem constantFiniteHopTransverseEdges_reciprocal_sum
    (c : TransversePhase) (D : Finset (ℤ × ℤ)) (F : ℤ → Finset TransverseIndex) :
    (∑ i ∈ constantFiniteHopTransverseEdges D F,
      (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹) =
      ∑ e ∈ D, ∑ q ∈ F (e.2-e.1),
        (transverseEdgeLength (transverseEdgeDisplacement c (e.2-e.1) q))⁻¹ :=
  Finset.sum_sigma D (fun e => F (e.2-e.1))
    (fun i => (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹)

/-- At any fixed axial degree, sufficiently small reciprocal displacement
sum over the omitted ordered edges excludes every flat energy. -/
theorem stationaryField_noFlat_finiteDegree_of_constantTransverse_largeDisplacement
    (M : ℕ) {a A m : ℝ} (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (hGfloor : ∀ z : Fin 2 → ℝ, m*(z 0^2+z 1^2) ≤ transverseQuadratic G z) :
    let D := finiteReferenceEdges (M/2) M
    ∃ δ > 0, ∀ (α : Cell → ℝ) (c : TransversePhase) (F : ℤ → Finset TransverseIndex),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree M α →
      (∀ e ∈ D, ∀ q ∉ F (e.2-e.1),
        mFourierCoeff (fun y => axialSliceFourierCoeff α y (e.2-e.1)) q = 0) →
      (∀ e ∈ D, ∀ q ∈ F (e.2-e.1), transverseEdgeDisplacement c (e.2-e.1) q ≠ 0) →
      (∑ i ∈ constantFiniteHopTransverseEdges D F,
        (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹) ≤ δ →
      ∀ E, ¬ Flat (stationaryField α (fun _ => G) c) E := by
  obtain ⟨g,hg,hpanel⟩ := exists_constantFiniteHop_phasePanel_uniform_gap G hGsym hm hGfloor
  obtain ⟨τ,hτ,hτ₁,L,hL,σ,hσ,hcriterion⟩ := exists_finiteDegree_noFlat_criterion M ha haA hg
  obtain ⟨δ,hδ,hphase⟩ := hpanel L hL.le
  refine ⟨δ,hδ,fun α c F hs hfloor hcap hdegree hαF hdisp hsum E => ?_⟩
  let J := M/2+M
  let rows := finiteReferenceTraceRows J
  let D := finiteReferenceEdges (M/2) M
  obtain ⟨b,_,hcenter,havoid⟩ := hphase E c D F hdisp hsum
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  let hG (i j : Fin 2) : Continuous (fun _ : TransverseCell => G i j) := continuous_const
  have hGpos (y : TransverseCell) (z : TransversePhase) (hz : z ≠ 0) :
      0 < ∑ i, ∑ j, G i j*(z i*z j) := constantTransverse_pointwisePositive G hm hGfloor y z hz
  let hA := continuous_boundedField (stationaryField_continuous α (fun _ => G) c hα hG)
  let hB := transverseReferenceBounded (fun _ => G) hG c
  let s : ℂ := (τ : ℂ)*Complex.I
  let χ := constantFiniteHopShellProjection G E L b c rows
  have hsmall : ‖χ.comp ((finiteAxialBridge α hα s D).comp χ)‖ ≤ σ := by
    have hzero := constantFiniteHop_finiteAxialBridge_shellCompression_eq_zero α hα s G E L b c rows
      D F hαF havoid
    change χ.comp ((finiteAxialBridge α hα s D).comp χ) = 0 at hzero
    rw [hzero,norm_zero]
    exact hσ.le
  refine hcriterion α hs hfloor hcap hdegree (fun _ => G) hG (fun _ => hGsym) hGpos b c E χ
    (constantFiniteHopShellProjection_norm_le G E L b c rows) hcenter hsmall ?_
  dsimp only
  intro R R' hRR' hrows hrows'
  have hJ (r : ℤ) (hr : r ∈ rows) : |r| ≤ (J : ℤ) :=
    (mem_finiteReferenceTraceRows.mp hr).2
  have hs₁ : ‖s‖ ≤ 1 := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hτ]
    exact hτ₁
  have hApos := ha.trans_le haA
  have hαcap : ‖axialProfileMultiplier α hα‖ ≤ A := by
    apply axialProfileMultiplier_opNorm_le_cap α hα hApos.le
    intro x
    rw [abs_of_nonneg (ha.le.trans (hfloor x))]
    exact hcap x
  have hρ : 0 ≤ (τ*(2*Real.pi*a))⁻¹ := by positivity
  have hconj : conj s = (((-τ : ℝ) : ℂ)*Complex.I) := by
    simp only [s,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]
  exact constantFiniteHopShell_bothTails_opNorm_le α hα hdegree rows hJ G hGsym b c hA hB E s hs₁
    hApos.le hαcap hρ hL R R' hRR' hrows (hconj.symm ▸ hrows')

/-- The displacement test is applied to the axial slice coefficients
after the periodic shear. The bounds and axial degree transfer exactly. -/
theorem closedSlopeField_noFlat_finiteDegree_of_constantTransverse_largeDisplacement
    (M : ℕ) {a A m : ℝ} (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hGsym : ∀ i j, G i j = G j i)
    (hGfloor : ∀ z : Fin 2 → ℝ, m*(z 0^2+z 1^2) ≤ transverseQuadratic G z) :
    let D := finiteReferenceEdges (M/2) M
    ∃ δ > 0, ∀ (α ψ : Cell → ℝ) (c : TransversePhase) (F : ℤ → Finset TransverseIndex),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree M α →
      (∀ e ∈ D, ∀ q ∉ F (e.2-e.1),
        mFourierCoeff (fun y => axialSliceFourierCoeff (transportedAxialProfile α ψ) y (e.2-e.1)) q = 0) →
      (∀ e ∈ D, ∀ q ∈ F (e.2-e.1), transverseEdgeDisplacement c (e.2-e.1) q ≠ 0) →
      (∑ i ∈ constantFiniteHopTransverseEdges D F,
        (transverseEdgeLength (transverseEdgeDisplacement c (i.1.2-i.1.1) i.2))⁻¹) ≤ δ →
      ∀ E, ¬ Flat (closedSlopeField α (fun _ => G) c ψ) E := by
  obtain ⟨δ,hδ,h⟩ := stationaryField_noFlat_finiteDegree_of_constantTransverse_largeDisplacement
    M ha haA hm G hGsym hGfloor
  refine ⟨δ,hδ,fun α ψ c F hs hp hψ hfloor hcap hdegree hαF hdisp hsum E hflat => ?_⟩
  let β := transportedAxialProfile α ψ
  have hβfloor (x : Cell) : a ≤ β x := hfloor (displacementMap (shearDisplacement ψ) x)
  have hβcap (x : Cell) : β x ≤ A := hcap (displacementMap (shearDisplacement ψ) x)
  apply h β c F (transportedAxialProfile_periodicSmooth α ψ hs hψ) hβfloor hβcap
    (transportedAxialProfile_degree hs hp hψ hdegree) hαF hdisp hsum E
  exact fun k => (closedSlopeField_present_iff α (fun _ => G) c hp hψ k E).mp (hflat k)

end PeriodicAcoustic.Class38

