import PeriodicAcoustic.Class43FastOpticalProfiles
import PeriodicAcoustic.Class43FastTransverseShellAssembly
import PeriodicAcoustic.Class43ReferenceCriterion

/-! Original-coordinate omission on a quadratic window for a general
positive stationary transverse block. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class43

open Class35 Class37 Class38 Class39 Class41

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 3000000 in
/-- For the original wound field, the positive quadratic window and the
axial perturbation radius are fixed before the winding degree, energy
and perturbation are chosen. -/
theorem exists_quadraticWindow_noFlatOn_winding
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (v : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ))) (hvPos : ∀ x, 0 < v x)
    (β : TransverseFastCell → ℝ)
    (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x,
      amin ≤ v x * axialProfile a₀ x + β (transverseFastPoint x (N • transversePoint x)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 →
      0 < ∑ i, ∑ j, G y i j * (z i * z j)) :
    ∃ η > (0:ℝ), ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField
        (v * axialProfile a₀ + (fun x => β (transverseFastPoint x (N • transversePoint x))) + p) G 0)
        (Iic (η*(N:ℝ)^2)) := by
  have cv : Continuous v := Complex.continuous_re.comp hv.continuous
  obtain ⟨xmin,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty : (univ : Set Cell).Nonempty) cv.continuousOn
  have hvFloor (x : Cell) : v xmin ≤ v x := hmin (mem_univ x)
  obtain ⟨ap₀,hap₀,hpad₁⟩ :=
    (positiveField_iff_uniform (stationaryField_continuous (fun _ => 1) G 0 continuous_const hG)).mp
      (stationaryField_positive (fun _ => 1) G 0 (fun _ => zero_lt_one) hGpos)
  obtain ⟨Nbase,hBase⟩ := eventually_atTop.1 hFloor
  let idx (N : ℕ) : ℕ := max N Nbase
  let βN (N : ℕ) (x : Cell) := β (transverseFastPoint x (N • transversePoint x))
  let β' (N : ℕ) := βN (idx N)
  have hβ's (N : ℕ) : SmoothPeriodicScalar (fun x => (β' N x : ℂ)) :=
    transverseFastWinding_smooth hβ (idx N)
  obtain ⟨D₀,hD₀,_,hFast⟩ := exists_transverseFastAxialDerivativesBounded hβ 4
  have hRefS : SmoothPeriodicScalar (fun x => ((v * axialProfile a₀) x : ℂ)) := by
    have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
    change ContDiff ℝ ∞ (fun x : Phase => ((v * axialProfile a₀) (torusProjection x) : ℂ))
    simpa only [Pi.mul_apply, Complex.ofReal_mul, Function.comp_apply] using hv.mul h₀
  obtain ⟨C₀,hC₀,hRefB⟩ := exists_axialDerivativesBounded_of_smooth hRefS 4
  have hTot (N : ℕ) : AxialDerivativesBounded 4 (C₀ + D₀) (v * axialProfile a₀ + β' N) :=
    hRefB.add (hFast (idx N)) hRefS (hβ's N)
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let f := axialOpticalHalfDensity Ch.ψ J
  let dN (N : ℕ) := axialOpticalTransportedProfile Ch.ψ J (βN N)
  let UN (N : ℕ) := axialDensityCorrection (dN N) f
  obtain ⟨hds,hUs,hMeanD,hMeanU,hWind⟩ :=
    fixedAxialOptical_normalized_transverseFastProfiles a₀ ha₀ hper hpos β hβ hMean
  let d := opticalTransverseFastProfile Ch.ψ J β
  let U := transverseFastDensityCorrection d f
  have hd : Continuous d := transverseFastProjection_quotient.continuous_iff.mpr hds.continuous
  have hU : Continuous U := transverseFastProjection_quotient.continuous_iff.mpr hUs.continuous
  have cd (N : ℕ) : Continuous (dN N) := by
    have he : (fun x : Cell => d (transverseFastPoint x (N • transversePoint x))) = dN N :=
      (hWind N).1
    rw [← he]
    exact Complex.continuous_re.comp (transverseFastWinding_smooth hds N).continuous
  have cU (N : ℕ) : Continuous (UN N) := by
    have he : (fun x : Cell => U (transverseFastPoint x (N • transversePoint x))) = UN N :=
      (hWind N).2
    rw [← he]
    exact Complex.continuous_re.comp (transverseFastWinding_smooth hUs N).continuous
  have hTransfer := exists_quadraticWindow_noFlatOn_fixedOptical_of_shell_clearance
    a₀ ha₀ hper hpos v hvt hv (hvPos xmin) hvFloor β' hβ's ha (add_nonneg hC₀ hD₀) hD₀
    (fun N x => hBase (idx N) (le_max_right _ _) x) hTot (fun N => hFast (idx N))
    G hG hGsym hGpos hap₀ (by
      dsimp only
      intro cd' cU' cutoff τ hτ rows L δ hL hδ
      obtain ⟨η,hη,hSelect⟩ := exists_quadraticWindow_finiteOmittedAxialMatrix_compression_le
        G hG hGsym hGpos hap₀ hpad₁ cutoff rows ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
        hL.le hδ d U hd hU hMeanD hMeanU dN UN cd cU
        (fun N x => (congrFun (hWind N).1 x).symm)
        (fun N x => (congrFun (hWind N).2 x).symm)
      refine ⟨η,hη,?_⟩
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
      rwa [hdOp,hUOp])
  obtain ⟨η,hη,ε,hε,hOmit⟩ := hTransfer
  refine ⟨η,hη,ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop Nbase,hOmit] with N hN h
  have he : idx N = N := max_eq_left hN
  intro p hp hb
  simpa only [β',he] using h p hp hb

/-- In particular, the product-mean family of Class 43 omits every
energy in one fixed quadratic window for all sufficiently large windings. -/
theorem exists_class43_growing_window
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (a₁ : TransverseCell → ℝ)
    (ha₁ : ContDiff ℝ ∞ (fun y : TransversePhase => a₁ (fun j => (y j : UnitAddCircle))))
    (ha₁pos : ∀ y, 0 < a₁ y)
    (β : TransverseFastCell → ℝ)
    (hβ : ContDiff ℝ ∞ (β ∘ transverseFastProjection))
    (hMean : ∀ x : Cell, (∫ u : TransverseCell, β (transverseFastPoint x u)) = 0)
    {amin : ℝ} (ha : 0 < amin)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x,
      amin ≤ a₁ (transversePoint x) * axialProfile a₀ x +
        β (transverseFastPoint x (N • transversePoint x)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 →
      0 < ∑ i, ∑ j, G y i j * (z i * z j)) :
    ∃ η > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      NoFlatOn (stationaryField (fun x => a₁ (transversePoint x) * axialProfile a₀ x +
        β (transverseFastPoint x (N • transversePoint x))) G 0) (Iic (η*(N:ℝ)^2)) := by
  let v := a₁ ∘ transversePoint
  have hvt : TransverseFunction v := by
    intro x y hxy
    have hpoint : transversePoint x = transversePoint y :=
      funext fun j => hxy j.succ (Fin.succ_ne_zero j)
    exact congrArg a₁ hpoint
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := by
    have hproj : ContDiff ℝ ∞ (fun x : Phase => fun j : Fin 2 => x j.succ) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp (ha₁.comp hproj)
  obtain ⟨η,hη,ε,hε,h⟩ := exists_quadraticWindow_noFlatOn_winding a₀ ha₀ hper hpos
    v hvt hv (fun x => ha₁pos (transversePoint x)) β hβ hMean ha hFloor G hG hGsym hGpos
  have hz : SmoothPeriodicScalar (fun _ : Cell => (0:ℂ)) := contDiff_const
  have hzero (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext x
      exact deriv_const _ _
  have hb : AxialDerivativesBounded 4 ε (0 : Cell → ℝ) := by
    intro n _ x
    rw [hzero n,Pi.zero_apply,abs_zero]
    exact hε.le
  refine ⟨η,hη,h.mono (fun N hN => ?_)⟩
  change NoFlatOn (stationaryField
    (v * axialProfile a₀ + fun x => β (transverseFastPoint x (N • transversePoint x))) G 0)
    (Iic (η*(N:ℝ)^2))
  simpa only [add_zero] using hN 0 hz hb

end PeriodicAcoustic.Class43
