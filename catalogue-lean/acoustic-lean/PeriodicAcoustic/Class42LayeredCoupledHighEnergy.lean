import PeriodicAcoustic.Class42LayeredMatrixJoin
import PeriodicAcoustic.Class42LayeredSlowOptical
import PeriodicAcoustic.Class42LayeredSlowOmittedMatrix
import PeriodicAcoustic.Class42LayeredPhysicalWinding
import PeriodicAcoustic.Class41LayeredWindingWindow

/-! The original-coordinate coupled layered high-energy theorem.
A common real phase controls the two parts of the omitted crossing. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem densityCorrection_add_smooth
    (d e f : Cell → ℝ)
    (hd : SmoothPeriodicScalar (fun x => (d x : ℂ)))
    (he : SmoothPeriodicScalar (fun x => (e x : ℂ))) :
    axialDensityCorrection (d+e) f = axialDensityCorrection d f+axialDensityCorrection e f := by
  have hs : SmoothPeriodicScalar (fun x => ((d+e) x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => ((d+e) (torusProjection x) : ℂ))
    simpa only [Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hd.add he
  funext x
  have h := axialDensityCorrection_sub (d+e) d f hs hd x
  rw [add_sub_cancel_left] at h
  change axialDensityCorrection (d+e) f x = axialDensityCorrection d f x+axialDensityCorrection e f x
  linarith only [h]

private theorem axialProfileMultiplier_congr
    {u v : Cell → ℝ} (h : u = v) (hu : Continuous u) (hv : Continuous v) :
    axialProfileMultiplier u hu = axialProfileMultiplier v hv := by
  subst v
  rfl

set_option maxHeartbeats 5000000 in
/-- An eventual positive floor for the original layered modulated
profile gives one high cutoff and one positive axial perturbation radius. -/
theorem exists_layeredCoupled_highEnergy_omission
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (a₁ B F : UnitAddCircle → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun z : ℝ => a₁ (z : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun z : ℝ => B (z : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun z : ℝ => F (z : UnitAddCircle)))
    (ha₁pos : ∀ z, 0 < a₁ z) (hBpos : ∀ z, 0 < B z) (hFpos : ∀ z, 0 < F z)
    (slow : Cell → ℝ) (hSlow : SmoothPeriodicScalar (fun x => (slow x : ℂ)))
    (hLast : ∀ x : Cell, slow ![x 0,x 1,0] = slow x)
    (hMeanSlow : ∀ t : UnitAddCircle, (∫ u : UnitAddCircle, slow ![t,u,0]) = 0)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      a ≤ layeredCoupledSlowProfile a₀ a₁ B slow x + β (fastCirclePoint x (N • x 1))) :
    ∃ ε > 0, ∃ T : ℝ, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField
        (fun x => layeredCoupledSlowProfile a₀ a₁ B slow x + β (fastCirclePoint x (N • x 1)) + p x)
        (layeredTransverseMatrix B 0 F) 0) (Ici T) := by
  let hB := continuous_of_smooth_circle hBs
  let hF := continuous_of_smooth_circle hFs
  let G := layeredTransverseMatrix B 0 F
  let hG := layeredTransverseMatrix_continuous B 0 F hB continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B 0 F
  obtain ⟨g,hg,hBa,hFa⟩ := exists_layeredTransverse_common_floor B F hBs hFs hBpos hFpos
  let hG₀ := layeredTransverseMatrix_zeroCross_nonnegative_of_floor B F hg hBa hFa
  have hGpos := layeredTransverseMatrix_positive B 0 F hFpos (fun z => by
    simpa [layeredPerpendicularConductivity] using hBpos z)
  obtain ⟨Bmax,hBmax⟩ := isCompact_univ.bddAbove_image hB.continuousOn
  obtain ⟨Fmax,hFmax⟩ := isCompact_univ.bddAbove_image hF.continuousOn
  have hBhi (z : UnitAddCircle) : B z ≤ Bmax := hBmax (mem_image_of_mem B (mem_univ z))
  have hFhi (z : UnitAddCircle) : F z ≤ Fmax := hFmax (mem_image_of_mem F (mem_univ z))
  have hBb (z : UnitAddCircle) : g ≤ B z ∧ B z ≤ Bmax := ⟨hBa z,hBhi z⟩
  have hFb (z : UnitAddCircle) : g ≤ F z ∧ F z ≤ Fmax := ⟨hFa z,hFhi z⟩
  have hBmaxPos : 0 < Bmax := (hBpos 0).trans_le (hBhi 0)
  let v (x : Cell) := a₁ (x 2)
  have hvt : TransverseFunction v := fun _ _ h => congrArg a₁ (h 2 (by decide))
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := layeredOpticalLastScalar_smooth a₁ ha₁
  obtain ⟨vmin,hvmin,hvFloor,_⟩ :=
    exists_layeredTransverse_common_floor a₁ a₁ ha₁ ha₁ ha₁pos ha₁pos
  let slowB (x : Cell) := B (x 2)*slow x
  have hSlowB : SmoothPeriodicScalar (fun x => (slowB x : ℂ)) := by
    have h := layeredOpticalLastScalar_smooth B hBs
    change ContDiff ℝ ∞ (fun y : Phase => (slowB (torusProjection y) : ℂ))
    simpa only [slowB,Complex.ofReal_mul,Function.comp_apply] using h.mul hSlow
  have hBase : SmoothPeriodicScalar (fun x => (layeredCoupledSlowProfile a₀ a₁ B slow x : ℂ)) :=
    layeredCoupledSlowProfile_smooth a₀ ha₀ hper a₁ B ha₁ hBs slow hSlow
  obtain ⟨C₀,hC₀,hBaseB⟩ := exists_axialDerivativesBounded_of_smooth hBase 4
  obtain ⟨D₀,hD₀,hSlowBudget⟩ := exists_axialDerivativesBounded_of_smooth hSlowB 4
  obtain ⟨D₁,hD₁,_,hFastBudget⟩ := exists_fastAxialDerivativesBounded hβ 4
  obtain ⟨Nbase,hNbase⟩ := eventually_atTop.mp hFloor
  let idx (N : ℕ) := max N Nbase
  let w (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  let β' (z : ℝ × ℕ) := slowB+w (idx z.2)
  let l := (atTop : Filter ℝ) ×ˢ (atTop : Filter ℕ)
  have hws (N : ℕ) : SmoothPeriodicScalar (fun x => (w N x : ℂ)) := fastWinding_smooth hβ N
  have hβ' (z : ℝ × ℕ) : SmoothPeriodicScalar (fun x => (β' z x : ℂ)) := by
    change ContDiff ℝ ∞ (fun y : Phase => (β' z (torusProjection y) : ℂ))
    simpa only [β',Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using
      hSlowB.add (hws (idx z.2))
  have hSum (z : ℝ × ℕ) :
      v*axialProfile a₀+β' z = (layeredCoupledSlowProfile a₀ a₁ B slow)+w (idx z.2) := by
    funext x
    simp only [v,β',Pi.add_apply,Pi.mul_apply,slowB,layeredCoupledSlowProfile]
    ring
  have hFloor' (z : ℝ × ℕ) (x : Cell) : a ≤ (v*axialProfile a₀+β' z) x := by
    rw [hSum]
    exact hNbase (idx z.2) (le_max_right _ _) x
  have hTotalB (z : ℝ × ℕ) : AxialDerivativesBounded 4 (C₀+D₁) (v*axialProfile a₀+β' z) := by
    rw [hSum]
    exact hBaseB.add (hFastBudget (idx z.2)) hBase (hws (idx z.2))
  have hDiffB (z : ℝ × ℕ) : AxialDerivativesBounded 4 (D₀+D₁) (β' z) :=
    hSlowBudget.add (hFastBudget (idx z.2)) hSlowB (hws (idx z.2))
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  let d₀ := axialOpticalTransportedProfile D.ψ J slowB
  let U₀ := axialDensityCorrection d₀ f
  let d₁ (N : ℕ) := axialOpticalTransportedProfile D.ψ J (w N)
  let U₁ (N : ℕ) := axialDensityCorrection (d₁ N) f
  let d (z : ℝ × ℕ) := axialOpticalTransportedProfile D.ψ J (β' z)
  let U (z : ℝ × ℕ) := axialDensityCorrection (d z) f
  let ds := axialOpticalTransportedProfile D.ψ J slow
  let Us := axialDensityCorrection ds f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJp := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJp
  have hfp := axialOpticalHalfDensity_pos D.ψ J hJp
  have hd₀s := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J slowB hJs hSlowB
  have hU₀s := axialDensityCorrection_smooth d₀ f hd₀s hfs hfp
  have hd₁s (N : ℕ) := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (w N) hJs (hws N)
  have hU₁s (N : ℕ) := axialDensityCorrection_smooth (d₁ N) f (hd₁s N) hfs hfp
  let cd₀ : Continuous d₀ := Complex.continuous_re.comp hd₀s.continuous
  let cU₀ : Continuous U₀ := Complex.continuous_re.comp hU₀s.continuous
  let cd₁ (N : ℕ) : Continuous (d₁ N) := Complex.continuous_re.comp (hd₁s N).continuous
  let cU₁ (N : ℕ) : Continuous (U₁ N) := Complex.continuous_re.comp (hU₁s N).continuous
  let cdS (N : ℕ) : Continuous (d₀+d₁ N) := cd₀.add (cd₁ N)
  let cUS (N : ℕ) : Continuous (U₀+U₁ N) := cU₀.add (cU₁ N)
  have hdEq (z : ℝ × ℕ) : d z = d₀+d₁ (idx z.2) := by
    funext x
    simp only [d,β',d₀,d₁,axialOpticalTransportedProfile,Pi.add_apply,mul_add]
  have hUEq (z : ℝ × ℕ) : U z = U₀+U₁ (idx z.2) := by
    change axialDensityCorrection (d z) f = U₀+U₁ (idx z.2)
    rw [hdEq z]
    exact densityCorrection_add_smooth d₀ (d₁ (idx z.2)) f hd₀s (hd₁s (idx z.2))
  obtain ⟨hdFactor,hUFactor,hdMean,hUMean,hds,hUs⟩ :=
    fixedAxialOptical_layeredSlow_factor_and_zeroMode a₀ ha₀ hper hpos B slow hSlow hLast hMeanSlow
  have hOmit := eventually_noFlatOn_layered_fixedOptical_of_shell_clearance
    l (fun z : ℝ × ℕ => Ici z.1) a₀ ha₀ hper hpos v hvt hv hvmin (fun x => hvFloor (x 2))
    β' hβ' ha (add_nonneg hC₀ hD₁) (add_nonneg hD₀ hD₁) hFloor' hTotalB hDiffB
    G hG hGsym hGpos hg (by
      dsimp only
      intro cd cU N τ _hτ rows L δ hL hδ
      let s := (Real.pi : ℂ)+(τ : ℂ)*Complex.I
      obtain ⟨T,_,hSlow⟩ := exists_layeredSlowOmittedMatrix_badPhase_of_highEnergy
        F B hF hB hFs hBs hg hFb hBmaxPos (fun z => (hBpos z).le) hBhi hL.le hG hGsym hG₀
        N s rows d₀ U₀ ds Us cd₀ cU₀ hds hUs hdFactor hUFactor hdMean hUMean (half_pos hδ)
      let K₀ := finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks s (axialProfileMultiplier d₀ cd₀) (axialProfileMultiplier U₀ cU₀))
      have hSlow' : ∀ᶠ E : ℝ in atTop, ∃ bad : Set (ℝ × ℝ), MeasurableSet bad ∧
          volume bad ≤ ENNReal.ofReal ((2*Real.pi)^2/2) ∧
          ∀ p ≥ 0, ∀ (hell : RealElliptic (stationaryField (fun _ => p) G 0) g),
            E+L < p*(2*Real.pi)^2 →
            ∀ b ∈ Ioc 0 (2*Real.pi) ×ˢ Ioc 0 (2*Real.pi), b ∉ bad →
              let χ := finitePaddedShellProjection rows
                (fun r => (paddedTransverseRowShell G hG hGsym p hg hell ![b.1,b.2] 0 E L r).starProjection)
              ‖χ.comp (K₀.comp χ)‖ ≤ δ/2 :=
        (eventually_ge_atTop T).mono (fun E hE => by
        obtain ⟨bad,hbad,hArea,hb⟩ := hSlow E hE
        refine ⟨bad,hbad,hArea,?_⟩
        intro p hp hell hPad b hbBox hbOut
        exact hb b hbBox hbOut p hp g hg hell hPad)
      have hFast := eventually_exists_layeredFastOmittedMatrix_clearance_outside
        F B hF hB hFs hBs hg hFb hg hBb hg hG hGsym hG₀ a₀ ha₀ hper hpos β hβ hMean
        d₁ U₁ cd₁ cU₁ hd₁s hU₁s (fun N => ⟨rfl,rfl⟩) N s rows hL.le (half_pos hδ)
      have hMatrix := eventually_exists_layeredSlowFastOmittedMatrix_clearance F B hg hBa hFa
        hG hGsym N s rows hL.le d₀ U₀ cd₀ cU₀ d₁ U₁ cd₁ cU₁ cdS cUS hSlow' hFast
      have hLate := (Eventually.of_forall (fun _ : ℝ => True.intro) : ∀ᶠ t in atTop, True).prod_mk
        (eventually_ge_atTop Nbase)
      filter_upwards [hMatrix,hLate] with z hz hLateZ
      intro E hE
      obtain ⟨b,p,hell,hSmall⟩ := hz E hE
      refine ⟨b,p,hell,?_⟩
      have hi : idx z.2 = z.2 := max_eq_left hLateZ.2
      have hD' : d z = d₀+d₁ z.2 := by rw [hdEq z,hi]
      have hU' : U z = U₀+U₁ z.2 := by rw [hUEq z,hi]
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell G hG hGsym p hg hell b 0 E L r).starProjection)
      change ‖χ.comp ((finiteOmittedAxialMatrix N rows
        (class39OmittedBlocks s (axialProfileMultiplier (d z) (cd z))
          (axialProfileMultiplier (U z) (cU z)))).comp χ)‖ ≤ δ
      rw [axialProfileMultiplier_congr hD' (cd z) (cdS z.2),
        axialProfileMultiplier_congr hU' (cU z) (cUS z.2)]
      exact hSmall)
  obtain ⟨ε,hε,hEv⟩ := hOmit
  obtain ⟨pT,hT,pN,hN,hPair⟩ := eventually_prod_iff.mp hEv
  obtain ⟨T,hT⟩ := hT.exists
  refine ⟨ε,hε,T,?_⟩
  filter_upwards [hN,eventually_ge_atTop Nbase] with N hN hNB
  intro p hp hpb E hE
  have h := hPair hT hN p hp hpb E (Or.inl hE)
  have hi : idx N = N := max_eq_left hNB
  have hα :
      v*axialProfile a₀+β' (T,N)+p =
        (fun x => layeredCoupledSlowProfile a₀ a₁ B slow x+β (fastCirclePoint x (N • x 1))+p x) := by
    rw [hSum (T,N)]
    change (layeredCoupledSlowProfile a₀ a₁ B slow+w (idx N))+p = _
    rw [hi]
    rfl
  rw [hα] at h
  exact h

end PeriodicAcoustic.Class42
