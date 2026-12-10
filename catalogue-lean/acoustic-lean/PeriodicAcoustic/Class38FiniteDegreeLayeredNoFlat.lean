import PeriodicAcoustic.Class38FiniteDegreeCriterion
import PeriodicAcoustic.Class38FiniteLayeredHopTransfer
import PeriodicAcoustic.Class38FiniteLayeredBound
import PeriodicAcoustic.Class38SmoothLayerEnvelope
import PeriodicAcoustic.Class37AxialDegreeShear

/-! At fixed smooth diagonal layered conductivity, high transverse support
of every nonzero axial harmonic excludes flat energies at any finite degree. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class31 Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- An axially finite layered profile can have an arbitrary axial mean.
Each nonzero harmonic has its own envelope in the first transverse variable,
with all envelopes subject to the same Fourier cutoff and norm cap. -/
theorem stationaryField_noFlat_of_finiteDegree_layered_highSupport
    (M : ℕ) {a A H : ℝ} (ha : 0 < a) (haA : a ≤ A) (hH : 0 ≤ H)
    (B F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z) :
    ∃ K₀ : ℕ,
      ∀ (α : Cell → ℝ) (c₁ : ℝ) (K : ℕ) (γ : ℤ → C(UnitAddCircle,ℂ)),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree M α →
      K₀ ≤ K → 2*(M : ℝ)*|c₁| ≤ (K : ℝ) →
      (∀ j : ℤ, j ≠ 0 → |j| ≤ (M : ℤ) →
        Summable (fourierCoeff (γ j)) ∧ ‖firstChannelEnvelopeL2 (γ j)‖ ≤ H ∧
        (∀ q : ℤ, q.natAbs < K → fourierCoeff (γ j) q = 0) ∧
        ∀ y : TransverseCell, axialSliceFourierCoeff α y j = (B (y 1) : ℂ)*γ j (y 0)) →
      ∀ E : ℝ, ¬ Flat (stationaryField α (layeredTransverseMatrix B 0 F) ![c₁,0]) E := by
  let G := layeredTransverseMatrix B 0 F
  have hBcont := continuous_of_smooth_circle hB
  have hFcont := continuous_of_smooth_circle hF
  have hG := layeredTransverseMatrix_continuous B 0 F hBcont continuous_const hFcont
  have hGsym := layeredTransverseMatrix_symmetric B 0 F
  have hApos : ∀ z, 0 < layeredPerpendicularConductivity B 0 F z := by
    intro z
    simpa only [layeredPerpendicularConductivity,Pi.zero_apply,zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div,sub_zero] using hBpos z
  have hGpos := layeredTransverseMatrix_positive B 0 F hFpos hApos
  have hG₀ (y : TransverseCell) (z : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hGpos y z hz).le
  have hJ₀ : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hthin := (layeredTransverseMatrix_uniformThinBand_and_centralGap B 0 F hB hJ₀ hF hFpos hApos).1
  obtain ⟨g,hg,hphase⟩ := exists_finiteLayeredHop_phasePanel G hG hGsym hGpos hthin
  obtain ⟨τ,hτ,hτ₁,L,hL,σ,hσ,hcriterion⟩ := exists_finiteDegree_noFlat_criterion M ha haA hg
  let J := M/2+M
  let rows := finiteReferenceTraceRows J
  let D := finiteReferenceEdges (M/2) M
  let κ := finiteLayeredHopClearance D
  have hκ : 0 < κ := finiteLayeredHopClearance_pos D
  let Z := (2*Real.pi*J+1)^2
  let μ := (D.card : ℝ)*Z*(2*L/κ)
  have hμ : 0 ≤ μ := by dsimp only [μ,Z]; positivity
  obtain ⟨K₀,hcut⟩ := exists_layeredBridgeReciprocalCutoff 0 μ H hμ hH hσ
  refine ⟨K₀,fun α c₁ K γ hs hfloor hcap hdegree hK hshift hγ E => ?_⟩
  obtain ⟨b,_,hcenter,hgap⟩ := hphase E c₁ D
  obtain ⟨hK₂,_,hsmall⟩ := hcut K hK
  let c : TransversePhase := ![c₁,0]
  let d := (2*Real.pi)^2
  have hdpos : 0 < d := by dsimp only [d]; positivity
  let t := (|E+L|+1)/d
  have ht : 0 < t := div_pos (by positivity) hdpos
  have hhi : E+L < t*d := by
    dsimp only [t]
    rw [div_mul_cancel₀ _ hdpos.ne']
    linarith only [le_abs_self (E+L)]
  let A₀ := stationaryField (fun _ => t) G 0
  have hcont := stationaryField_continuous (fun _ => t) G 0 continuous_const hG
  let hA₀ := continuous_boundedField hcont
  obtain ⟨t₀,ht₀,hell⟩ := (positiveField_iff_uniform hcont).mp
    (stationaryField_positive (fun _ => t) G 0 (fun _ => ht) hGpos)
  let Q (r : ℤ) := (paddedTransverseRowShell G hG hGsym t ht₀ hell b c E L r).starProjection
  let χ := finitePaddedShellProjection rows Q
  have hQadj (r : ℤ) : (Q r).adjoint = Q r := isSelfAdjoint_starProjection _
  have hχnorm : ‖χ‖ ≤ 1 := finitePaddedShellProjection_norm_le rows Q (fun r _ => by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _)
  have hχadj : χ.adjoint = χ := finitePaddedShellProjection_adjoint rows Q (fun r _ => hQadj r)
  have hQzero (r : ℤ) (f : CellL2) : axialL2Projection 0 (Q r f) = Q r f :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ ht.le ht₀ hell b c hhi r
      ((paddedTransverseRowShell G hG hGsym t ht₀ hell b c E L r).starProjection_apply_mem f)
  have hrow (r : ℤ) (hr : r ∈ rows) (f : CellL2) : axialTraceToZero r (χ f) = Q r (axialTraceToZero r f) :=
    axialTraceToZero_finitePaddedShellProjection rows Q hr (hQzero r) f
  have hentry (x : Cell) : A₀ x 1 1 = B (x 2) := by
    change paddedTransverseMatrix t (G (transversePoint x)) (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  let s : ℂ := (τ : ℂ)*Complex.I
  have hsn : ‖s‖ = τ := by
    dsimp only [s]
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ.le]
  let U := (2*L/κ)*H*Real.sqrt (8*((K-1 : ℕ) : ℝ)⁻¹)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hedge (e : ℤ × ℤ) (he : e ∈ D) :
      ‖χ.comp ((finiteAxialHop α hα s e.2 e.1).comp χ)‖ ≤ Z*U := by
    obtain ⟨⟨hm,hr⟩,_,hd⟩ := mem_finiteReferenceEdges.mp he
    obtain ⟨hsum,hnorm,hhigh,henv⟩ := hγ (e.2-e.1) (sub_ne_zero.mpr (finiteReferenceEdge_ne he)) hd
    have hshift' := finiteLayeredHop_displacement_budget c₁ hd hshift
    have hmodel := layeredFiniteHop_paddedShellBridge_opNorm_le B F hBcont hFcont t ht₀ hell b c₁ E hL.le hκ
      e.1 e.2 (γ (e.2-e.1)) hsum hK₂ hshift' hhigh (hgap e he)
    dsimp only at hmodel
    have hmodel' : ‖layeredShellBridge (Q e.2) (Q e.1) (fieldEntryCLM A₀ hA₀ 1 1) (γ (e.2-e.1))‖ ≤ U :=
      hmodel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by positivity)) (Real.sqrt_nonneg _))
    have hZ : ‖axialHopMomentum s e.2 e.1‖ ≤ Z := by
      refine (axialHopMomentum_norm_le s e.2 e.1 (mem_finiteReferenceTraceRows.mp hr).2
        (mem_finiteReferenceTraceRows.mp hm).2).trans ?_
      unfold Z
      exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (hsn ▸ hτ₁)) 2
    exact (finiteAxialHop_compression_opNorm_le_of_layered_model α hα s e.2 e.1 A₀ hA₀ B hBcont hentry
      (γ (e.2-e.1)) henv χ (Q e.2) (Q e.1) hχadj (hQadj e.2) (hrow e.2 hr) (hrow e.1 hm) hmodel').trans
      (mul_le_mul_of_nonneg_right hZ hU)
  have hχcomp : ‖χ.comp ((finiteAxialBridge α hα s D).comp χ)‖ ≤ σ := by
    refine (finiteAxialBridge_compression_norm_le_of_sum α hα s D χ (fun _ => Z*U) hedge).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine le_of_lt (lt_of_eq_of_lt ?_ hsmall)
    dsimp only [μ,U]
    ring
  apply hcriterion α hs hfloor hcap hdegree G hG hGsym hGpos b c E χ hχnorm hcenter hχcomp
  dsimp only
  intro R R' hRR' hrows hrows'
  let hA := continuous_boundedField (stationaryField_continuous α G c hα hG)
  let hReference := transverseReferenceBounded G hG c
  have hAcap : 0 < A := ha.trans_le haA
  have hcapL2 := axialProfileMultiplier_opNorm_le_cap α hα hAcap.le fun x => by
    simpa only [abs_of_nonneg (ha.le.trans (hfloor x))] using hcap x
  have hρ : 0 ≤ (τ*(2*Real.pi*a))⁻¹ := by positivity
  exact finitePaddedShell_bothTails_opNorm_le α hα hdegree rows (fun r hr => (mem_finiteReferenceTraceRows.mp hr).2)
    G hG hGsym b c hA hReference E s (by rw [hsn]; exact hτ₁) t ht₀ hell hAcap.le hcapL2 hρ hL R R' hRR'
    hrows (by simpa only [s,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul] using hrows')

/-- In the original closed-slope field the envelope condition is measured
after the shear. Smooth envelopes may have infinite Fourier support. -/
theorem closedSlopeField_noFlat_of_finiteDegree_layered_highSupport
    (M : ℕ) {a A H : ℝ} (ha : 0 < a) (haA : a ≤ A) (hH : 0 ≤ H)
    (B F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z) :
    ∃ K₀ : ℕ,
      ∀ (α ψ : Cell → ℝ) (c₁ : ℝ) (K : ℕ) (γ : ℤ → C(UnitAddCircle,ℂ)),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) → TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree M α →
      K₀ ≤ K → 2*(M : ℝ)*|c₁| ≤ (K : ℝ) →
      (∀ j : ℤ, j ≠ 0 → |j| ≤ (M : ℤ) →
        ContDiff ℝ ∞ (fun t : ℝ => γ j (t : UnitAddCircle)) ∧ ‖firstChannelEnvelopeL2 (γ j)‖ ≤ H ∧
        (∀ q : ℤ, q.natAbs < K → fourierCoeff (γ j) q = 0) ∧
        ∀ y : TransverseCell, axialSliceFourierCoeff (transportedAxialProfile α ψ) y j = (B (y 1) : ℂ)*γ j (y 0)) →
      ∀ E : ℝ, ¬ Flat (closedSlopeField α (layeredTransverseMatrix B 0 F) ![c₁,0] ψ) E := by
  obtain ⟨K₀,h⟩ := stationaryField_noFlat_of_finiteDegree_layered_highSupport M ha haA hH B F hB hF hBpos hFpos
  refine ⟨K₀,fun α ψ c₁ K γ hs hp hψ hfloor hcap hdegree hK hshift hγ E hflat => ?_⟩
  let β := transportedAxialProfile α ψ
  have hβfloor (x : Cell) : a ≤ β x := hfloor (displacementMap (shearDisplacement ψ) x)
  have hβcap (x : Cell) : β x ≤ A := hcap (displacementMap (shearDisplacement ψ) x)
  refine h β c₁ K γ (transportedAxialProfile_periodicSmooth α ψ hs hψ) hβfloor hβcap
    (transportedAxialProfile_degree hs hp hψ hdegree) hK hshift ?_ E
    (fun k => (closedSlopeField_present_iff α (layeredTransverseMatrix B 0 F) ![c₁,0] hp hψ k E).mp (hflat k))
  intro j hj hdegree'
  obtain ⟨hsm,hcap',hhigh,henv⟩ := hγ j hj hdegree'
  exact ⟨smooth_layerEnvelope_summable_fourierCoeff (γ j) hsm,hcap',hhigh,henv⟩

end PeriodicAcoustic.Class38
