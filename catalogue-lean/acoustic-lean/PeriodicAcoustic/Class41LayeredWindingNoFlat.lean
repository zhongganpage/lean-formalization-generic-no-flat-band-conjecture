import PeriodicAcoustic.Class37LayeredNoFlat
import PeriodicAcoustic.Class41FastOpticalProfiles
import PeriodicAcoustic.Class41LayeredFixedOptical
import PeriodicAcoustic.Class41WindingPhaseCompression

/-! From finite winding channel clearance to omission for the original
periodic divergence-form field. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2400000 in
/-- A positive optical reference and a joint zero-mean fast profile give
the physical winding family. The only spectral hypothesis is a common
phase clearing every dangerous channel in a finite family. -/
theorem eventually_noFlatOn_layered_winding_of_dangerous_clearance
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (v : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    {vmin : ℝ} (hvmin : 0 < vmin) (hvFloor : ∀ x, vmin ≤ v x)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x,
      amin ≤ v x*axialProfile a₀ x+β (fastCirclePoint x (N • x 1)))
    (B F : UnitAddCircle → ℝ) (hB : Continuous B) (hF : Continuous F)
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀) (hBa : ∀ z, ap₀ ≤ B z) (hFa : ∀ z, ap₀ ≤ F z)
    (I : ℕ → Set ℝ) (hI : ∀ N, I N ⊆ Ici 0)
    (hPhase :
      let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
      let hGsym := layeredTransverseMatrix_symmetric B 0 F
      ∀ L ≥ (0:ℝ), ∀ R : Finset (Fin 4 → ℤ), (∀ n ∈ R, n 0 ≠ 0) → ∀ D > (0:ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ E ∈ I N, ∃ (b : TransversePhase) (d : ℝ), 0 ≤ d ∧
        ∃ hell : RealElliptic (stationaryField (fun _ => d) (layeredTransverseMatrix B 0 F) 0) ap₀,
          E+L < d*(2*Real.pi)^2 ∧
          ∀ n ∈ R, ∀ m : ℤ,
            |b 0+2*Real.pi*(m:ℝ)+(2*Real.pi*(windingCharacterIndex N n 1:ℝ))/2| ≤
              D*Real.sqrt (E+L+1)/N →
            (firstChannelL2Projection m).comp
              (paddedTransverseRowShell (layeredTransverseMatrix B 0 F)
                hG hGsym d hap₀ hell b 0 E L 0).starProjection = 0) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField
        (v*axialProfile a₀+(fun x => β (fastCirclePoint x (N • x 1)))+p)
        (layeredTransverseMatrix B 0 F) 0) (I N ∪ Iio 0) := by
  let G := layeredTransverseMatrix B 0 F
  let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B 0 F
  have hBp (z : UnitAddCircle) := hap₀.trans_le (hBa z)
  have hFp (z : UnitAddCircle) := hap₀.trans_le (hFa z)
  have hGpos := layeredTransverseMatrix_positive B 0 F hFp (fun z => by
    simpa only [layeredPerpendicularConductivity,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,sub_zero] using hBp z)
  have hG₀ (y : TransverseCell) (z : TransversePhase) : 0 ≤ ∑ i, ∑ j, G y i j*(z i*z j) := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (hGpos y z hz).le
  obtain ⟨Nbase,hBase⟩ := eventually_atTop.1 hFloor
  let idx (N : ℕ) := max N Nbase
  let βN (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  let β' (N : ℕ) := βN (idx N)
  have hβ's (N : ℕ) : SmoothPeriodicScalar (fun x => (β' N x : ℂ)) :=
    fastWinding_smooth hβ (idx N)
  obtain ⟨D₀,hD₀,_,hFast⟩ := exists_fastAxialDerivativesBounded hβ 4
  have hRefS : SmoothPeriodicScalar (fun x => ((v*axialProfile a₀) x : ℂ)) := by
    have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
    change ContDiff ℝ ∞ (fun x : Phase => ((v*axialProfile a₀) (torusProjection x) : ℂ))
    simpa only [Pi.mul_apply,Complex.ofReal_mul,Function.comp_apply] using hv.mul h₀
  obtain ⟨C₀,hC₀,hRefB⟩ := exists_axialDerivativesBounded_of_smooth hRefS 4
  have hTot (N : ℕ) : AxialDerivativesBounded 4 (C₀+D₀) (v*axialProfile a₀+β' N) :=
    hRefB.add (hFast (idx N)) hRefS (hβ's N)
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let f := axialOpticalHalfDensity Ch.ψ J
  let d := opticalFastProfile Ch.ψ J β
  let U := fastDensityCorrection d f
  let dN (N : ℕ) := axialOpticalTransportedProfile Ch.ψ J (βN N)
  let UN (N : ℕ) := axialDensityCorrection (dN N) f
  obtain ⟨hds,hUs,hMeanD,hMeanU,hWind⟩ :=
    fixedAxialOptical_normalized_fastProfiles a₀ ha₀ hper hpos β hβ hMean
  have hd : Continuous d := fastTorusProjection_quotient.continuous_iff.mpr hds.continuous
  have hU : Continuous U := fastTorusProjection_quotient.continuous_iff.mpr hUs.continuous
  have cd (N : ℕ) : Continuous (dN N) := by
    have he : (fun x : Cell => d (fastCirclePoint x (N • x 1))) = dN N := (hWind N).1
    rw [← he]
    exact Complex.continuous_re.comp (fastWinding_smooth hds N).continuous
  have cU (N : ℕ) : Continuous (UN N) := by
    have he : (fun x : Cell => U (fastCirclePoint x (N • x 1))) = UN N := (hWind N).2
    rw [← he]
    exact Complex.continuous_re.comp (fastWinding_smooth hUs N).continuous
  have hTransfer := eventually_noFlatOn_layered_fixedOptical_of_shell_clearance
    atTop I a₀ ha₀ hper hpos v hvt hv hvmin hvFloor β' hβ's ha (add_nonneg hC₀ hD₀) hD₀
    (fun N x => hBase (idx N) (le_max_right _ _) x) hTot (fun N => hFast (idx N))
    G hG hGsym hGpos hap₀ (by
    dsimp only
    intro cd' cU' cutoff τ hτ rows L δ hL hδ
    have hSelect := eventually_exists_layeredWindingShellCompression_le
      B F hBs hBp hF hG hGsym hG₀ hap₀ cutoff rows
      ((Real.pi:ℂ)+(τ:ℂ)*Complex.I) hL.le hδ d U hd hU hMeanD hMeanU dN UN cd cU
      (fun N x => (congrFun (hWind N).1 x).symm) (fun N x => (congrFun (hWind N).2 x).symm)
      I hI (hPhase L hL.le)
    filter_upwards [eventually_ge_atTop Nbase,hSelect] with N hN h
    have he : idx N = N := max_eq_left hN
    intro E hE
    obtain ⟨b,ap,hell,hSmall⟩ := h E hE
    refine ⟨b,ap,hell,?_⟩
    let χ := finitePaddedShellProjection rows
      (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
    have hOp {g g' : Cell → ℝ} (hEq : g = g') (cg : Continuous g) (cg' : Continuous g') :
        axialProfileMultiplier g cg = axialProfileMultiplier g' cg' := by
      subst g'
      rfl
    have hdOp := hOp (congrArg dN he) (cd' N) (cd N)
    have hUOp := hOp (congrArg UN he) (cU' N) (cU N)
    change ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows
      (class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
        (axialProfileMultiplier (dN (idx N)) (cd' N))
        (axialProfileMultiplier (UN (idx N)) (cU' N)))).comp χ)‖ ≤ δ
    rw [hdOp,hUOp]
    exact hSmall)
  obtain ⟨ε,hε,hOmit⟩ := hTransfer
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop Nbase,hOmit] with N hN h
  have he : idx N = N := max_eq_left hN
  intro p hp hb
  simpa only [β',he] using h p hp hb

end PeriodicAcoustic.Class41
