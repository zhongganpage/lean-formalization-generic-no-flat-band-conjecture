import PeriodicAcoustic.Class38PaddedShellCriterion
import PeriodicAcoustic.Class38LayeredBridgeTransfer
import PeriodicAcoustic.Class38LayeredBridgeBound
import PeriodicAcoustic.Class38LayeredPhasePanel
import PeriodicAcoustic.Class38SmoothLayerEnvelope
import PeriodicAcoustic.Class37LayeredNoFlat
import PeriodicAcoustic.Class37AxialDegreeShear

/-! All-energy exclusion at fixed diagonal layered transverse conductivity.
The axial second harmonic may have infinite transverse support and a small
uniform error from the high-frequency separated envelope. -/

noncomputable section

open UnitAddTorus
open scoped BigOperators ContDiff InnerProductSpace

namespace PeriodicAcoustic.Class38

open Class35 Class37 Class43
attribute [local instance] circleHaarMeasureSpace

/-- For fixed bounds and a fixed smooth positive layered transverse matrix,
there are a high-support cutoff and an envelope error tolerance that work
for every energy. Only the second axial harmonic has a support condition. -/
theorem stationaryField_noFlat_degreeTwo_of_layered_highSupport
    {a A M : ℝ} (ha : 0 < a) (haA : a ≤ A) (hM : 0 ≤ M)
    (B F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z) :
    ∃ N₀ : ℕ, ∃ ε > 0,
      ∀ (α : Cell → ℝ) (c₁ : ℝ) (N : ℕ) (γ : C(UnitAddCircle,ℂ)),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree 2 α →
      N₀ ≤ N → 4*|c₁| ≤ (N : ℝ) → Summable (fourierCoeff γ) →
      ‖firstChannelEnvelopeL2 γ‖ ≤ M →
      (∀ q : ℤ, q.natAbs < N → fourierCoeff γ q = 0) →
      (∀ y : TransverseCell, ‖axialSliceFourierCoeff α y 2-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε) →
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
  have hJ : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hthin := (layeredTransverseMatrix_uniformThinBand_and_centralGap B 0 F hB hJ hF hFpos hApos).1
  obtain ⟨g,hg,hphase⟩ := exists_layeredTransverse_degreeTwo_phasePanel G hG hGsym hGpos hthin
  obtain ⟨τ,hτ,hτ₁,L,hL,σ,hσ,hcriterion⟩ := exists_degreeTwo_paddedShell_noFlat_criterion ha haA hg
  let S := (2*Real.pi)^2+1
  have hS : 0 < S := by dsimp only [S]; positivity
  let ε := σ/(2*S)
  have hε : 0 < ε := div_pos hσ (by positivity)
  let μ := 2*L/Real.pi^2
  have hμ : 0 ≤ μ := by dsimp only [μ]; positivity
  obtain ⟨N₀,hcut⟩ := exists_layeredBridgeReciprocalCutoff 0 μ M hμ hM hε
  refine ⟨N₀,ε,hε,fun α c₁ N γ hs hfloor hcap hdegree hN hd hsum hnorm hhigh herr E => ?_⟩
  obtain ⟨b,_,hcenter,_,hgap⟩ := hphase E c₁
  obtain ⟨hN₂,_,hsmall⟩ := hcut N hN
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
  let hsym := stationaryField_symmetric (fun _ => t) G 0 hGsym
  obtain ⟨t₀,ht₀,hell⟩ := (positiveField_iff_uniform hcont).mp
    (stationaryField_positive (fun _ => t) G 0 (fun _ => ht) hGpos)
  let k (r : ℤ) := linkedPhase (shiftedTransversePhase b c r) 0 0
  let W (r : ℤ) := paddedTransverseRowShell G hG hGsym t ht₀ hell b c E L r
  let Q (r : ℤ) := (W r).starProjection
  have hQadj (r : ℤ) : (Q r).adjoint = Q r := isSelfAdjoint_starProjection _
  have hQnorm (r : ℤ) : ‖Q r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    exact Submodule.norm_starProjection_apply_le _ _
  have hQzero (r : ℤ) (f : CellL2) : axialL2Projection 0 (Q r f) = Q r f :=
    paddedTransverseRowShell_axialZero_fixed G hG hGsym hG₀ ht.le ht₀ hell b c hhi r
      ((W r).starProjection_apply_mem f)
  have hli (j : Fin 3) (hj : j ≠ 1) : k 1 j = k (-1) j := by
    fin_cases j
    · rfl
    · exact (hj rfl).elim
    · change (b 1+c 1*(2*Real.pi*((1 : ℤ) : ℝ)))-0*0 =
        (b 1+c 1*(2*Real.pi*((-1 : ℤ) : ℝ)))-0*0
      simp [c]
  have hk₁ (r m : ℤ) : 2*Real.pi*(m : ℝ)+k r 1 = layeredFirstMomentum (b 0) c₁ r m := by
    change 2*Real.pi*(m : ℝ)+(b 0+c₁*(2*Real.pi*(r : ℝ))-0*0) = _
    rw [layeredFirstMomentum]
    ring
  have hsep (q : ℤ) (_ : N ≤ q.natAbs) (m : ℤ) :
      Real.pi^2*|((q : ℝ)+2*c₁)| ≤
        |(2*Real.pi*((m+q : ℤ) : ℝ)+k 1 1)^2-(2*Real.pi*(m : ℝ)+k (-1) 1)^2| := by
    rw [hk₁,hk₁]
    exact hgap m q
  have hd' : 2*|2*c₁| ≤ (N : ℝ) := by rw [abs_mul,abs_of_pos (by norm_num : 0 < (2 : ℝ)),← mul_assoc]; norm_num; exact hd
  have hmodel := layeredPhysicalShellBridge_add_opNorm_le A₀ hA₀ t₀ ht₀ hell hsym
    (stationary_layered_diagonal B F t) (stationary_layered_passiveInvariant_first B 0 F t)
    hli E hL.le (sq_pos_of_pos Real.pi_pos) γ hsum hN₂ hd' hhigh hsep
    (0 : CellL2 →L[ℂ] CellL2) (ε := 0) (by rw [norm_zero])
  let D := μ*‖firstChannelEnvelopeL2 γ‖*Real.sqrt (8*((N-1 : ℕ) : ℝ)⁻¹)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hDε : D ≤ ε := by
    apply le_of_lt
    refine lt_of_le_of_lt ?_ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hμ) (Real.sqrt_nonneg _)
  have hModel : ‖layeredShellBridge (Q 1) (Q (-1)) (fieldEntryCLM A₀ hA₀ 1 1) γ‖ ≤ D := by
    simpa only [add_zero,realFibreSpectralShellProjection,Q,W,D,μ,k,paddedTransverseRowShell] using hmodel
  have hentry (x : Cell) : A₀ x 1 1 = B (x 2) := by
    change paddedTransverseMatrix t (G (transversePoint x)) (0 : Fin 2).succ (0 : Fin 2).succ = _
    rw [paddedTransverseMatrix_succ_succ]
    rfl
  let hα : Continuous α := Complex.continuous_re.comp hs.continuous
  have hχ := degreeTwoPaddedShell_layered_compression_le α hα τ A₀ hA₀ B hBcont hentry γ
    Q hQadj hQnorm hQzero hD hε.le herr hModel
  apply hcriterion α hs hfloor hcap hdegree G hG hGsym hGpos b c E t t₀ ht₀ hell hcenter
  refine hχ.trans ?_
  calc
    _ ≤ S*(ε+ε) := mul_le_mul (by dsimp only [S]; nlinarith [mul_nonneg hτ.le (sub_nonneg.mpr hτ₁)])
      (add_le_add hDε le_rfl) (add_nonneg hD hε.le) hS.le
    _ = σ := by dsimp only [ε]; field_simp [hS.ne']; ring

/-- The high support and uniform error are measured after the shear. A
smooth envelope has the required absolute Fourier summability. -/
theorem closedSlopeField_noFlat_degreeTwo_of_layered_highSupport
    {a A M : ℝ} (ha : 0 < a) (haA : a ≤ A) (hM : 0 ≤ M)
    (B F : UnitAddCircle → ℝ)
    (hB : ContDiff ℝ ∞ (fun t : ℝ => B (t : UnitAddCircle)))
    (hF : ContDiff ℝ ∞ (fun t : ℝ => F (t : UnitAddCircle)))
    (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z) :
    ∃ N₀ : ℕ, ∃ ε > 0,
      ∀ (α ψ : Cell → ℝ) (c₁ : ℝ) (N : ℕ) (γ : C(UnitAddCircle,ℂ)),
      SmoothPeriodicScalar (fun x => (α x : ℂ)) → TransverseFunction ψ → ContDiff ℝ ∞ (ψ ∘ torusProjection) →
      (∀ x, a ≤ α x) → (∀ x, α x ≤ A) → AxialProfileDegree 2 α →
      N₀ ≤ N → 4*|c₁| ≤ (N : ℝ) → ContDiff ℝ ∞ (fun t : ℝ => γ (t : UnitAddCircle)) →
      ‖firstChannelEnvelopeL2 γ‖ ≤ M →
      (∀ q : ℤ, q.natAbs < N → fourierCoeff γ q = 0) →
      (∀ y : TransverseCell,
        ‖axialSliceFourierCoeff (transportedAxialProfile α ψ) y 2-(B (y 1) : ℂ)*γ (y 0)‖ ≤ ε) →
      ∀ E : ℝ, ¬ Flat (closedSlopeField α (layeredTransverseMatrix B 0 F) ![c₁,0] ψ) E := by
  obtain ⟨N₀,ε,hε,h⟩ := stationaryField_noFlat_degreeTwo_of_layered_highSupport ha haA hM B F hB hF hBpos hFpos
  refine ⟨N₀,ε,hε,fun α ψ c₁ N γ hs hp hψ hfloor hcap hdegree hN hd hγ hnorm hhigh herr E hflat => ?_⟩
  let β := transportedAxialProfile α ψ
  have hβfloor (x : Cell) : a ≤ β x := hfloor (displacementMap (shearDisplacement ψ) x)
  have hβcap (x : Cell) : β x ≤ A := hcap (displacementMap (shearDisplacement ψ) x)
  apply h β c₁ N γ (transportedAxialProfile_periodicSmooth α ψ hs hψ) hβfloor hβcap
    (transportedAxialProfile_degree hs hp hψ hdegree) hN hd
    (smooth_layerEnvelope_summable_fourierCoeff γ hγ) hnorm hhigh herr E
  exact fun k => (closedSlopeField_present_iff α (layeredTransverseMatrix B 0 F) ![c₁,0] hp hψ k E).mp (hflat k)

end PeriodicAcoustic.Class38
