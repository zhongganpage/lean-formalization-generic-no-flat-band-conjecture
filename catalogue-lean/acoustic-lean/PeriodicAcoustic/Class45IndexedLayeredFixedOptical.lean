import PeriodicAcoustic.Class45IndexedLayeredPerturbationUniform
import PeriodicAcoustic.Class41LayeredOpticalTolerance
import PeriodicAcoustic.Class42UniformAxialAlgebra

/-! Physical omission for indexed separated references under the fixed axial
optical chart and the actual mixed transverse shell clearance. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical ContDiff

namespace PeriodicAcoustic.Class45

open Class31 Class35 Class37 Class38 Class39 Class41 Class42 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem axialBudget_of_transverse {v : Cell → ℝ} (hv : TransverseFunction v)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (hCap : ∀ x, |v x| ≤ C) : AxialDerivativesBounded N C v := by
  have hz : realCoordinateDeriv 0 v = 0 := by
    funext x
    have h (t : ℝ) : v (x+coordinateShift 0 t) = v x := by
      apply hv
      intro j hj
      simp [coordinateShift,Pi.single_eq_of_ne hj]
    unfold realCoordinateDeriv
    simp only [h,deriv_const,Pi.zero_apply]
  have hzero : realCoordinateDeriv 0 (0 : Cell → ℝ) = 0 := funext (fun _ => deriv_const _ _)
  intro n _ x
  cases n with
  | zero => exact hCap x
  | succ n =>
    rw [Function.iterate_succ_apply,hz,(Function.IsFixedPt.iterate hzero n).eq,Pi.zero_apply,abs_zero]
    exact hC

set_option maxHeartbeats 3000000 in
/-- A common physical axial error radius works for all energies after the
fixed optical chart, with a possibly different transverse factor in each
reference. The hypothesis concerns the finite shell compression of the
transported fast profiles. -/
theorem eventually_noFlatOn_indexedLayered_fixedOptical_of_shell_clearance
    {ι : Type*} (l : Filter ι)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (v : ι → Cell → ℝ) (hvt : ∀ i, TransverseFunction (v i))
    (hv : ∀ i, SmoothPeriodicScalar (fun x => (v i x : ℂ)))
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hvmax : 0 ≤ vmax)
    (hvFloor : ∀ i x, vmin ≤ v i x) (hvCap : ∀ i x, |v i x| ≤ vmax)
    (β : ι → Cell → ℝ) (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    {a D₀ : ℝ} (ha : 0 < a) (hD₀ : 0 ≤ D₀)
    (hFloor : ∀ i x, a ≤ (v i*axialProfile a₀+β i) x)
    (hFastBudget : ∀ i, AxialDerivativesBounded 4 D₀ (β i))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hClear :
      let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let d (i : ι) := axialOpticalTransportedProfile Ch.ψ J (β i)
      let U (i : ι) := axialDensityCorrection (d i) (axialOpticalHalfDensity Ch.ψ J)
      ∀ (cd : ∀ i, Continuous (d i)) (cU : ∀ i, Continuous (U i))
        (cutoff : ℕ) {τ : ℝ}, 0 < τ →
        ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
        ∀ᶠ i in l, ∀ E : ℝ, 0 ≤ E → ∃ (b : TransversePhase) (ap : ℝ)
          (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
          let χ := finitePaddedShellProjection rows
            (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
          let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
            (axialProfileMultiplier (d i) (cd i)) (axialProfileMultiplier (U i) (cU i))
          ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField (v i*axialProfile a₀+β i+p) G 0) univ := by
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity Ch.ψ J
  let κ := 1/opticalLength a₀ (fun _ => 1)^2
  let αref (i : ι) (x : Cell) := κ*v i x
  let αBase (i : ι) := v i*axialProfile a₀+β i
  let d (i : ι) := axialOpticalTransportedProfile Ch.ψ J (β i)
  let U (i : ι) := axialDensityCorrection (d i) f
  let W (i : ι) := axialDensityCorrection (αref i) f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth Ch.ψ Ch.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos Ch.ψ J hJpos
  have hκ : 0 < κ := one_div_pos.mpr (sq_pos_of_pos
    (opticalLength_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)))
  have hRef (i : ι) : SmoothPeriodicScalar (fun x => (αref i x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (αref i (torusProjection x) : ℂ))
    simpa only [αref,Complex.ofReal_mul,Function.comp_apply] using
      (contDiff_const (c := (κ:ℂ))).mul (hv i)
  have hRefT (i : ι) : TransverseFunction (αref i) :=
    fun x y hxy => congrArg (fun r => κ*r) (hvt i x y hxy)
  have hRefBudget (i : ι) : AxialDerivativesBounded 1 (κ*vmax) (αref i) := by
    simpa only [abs_of_pos hκ] using
      axialDerivativesBounded_realScale (axialBudget_of_transverse (hvt i) 1 hvmax (hvCap i)) κ
  have hWS (i : ι) := axialDensityCorrection_smooth (αref i) f (hRef i) hfs hfpos
  let cW (i : ι) : Continuous (W i) := Complex.continuous_re.comp (hWS i).continuous
  let W₀ (i : ι) := axialProfileMultiplier (W i) (cW i)
  obtain ⟨Wcap,hWcap,hWbase⟩ := exists_axialDerivativesBounded_of_smooth
    (axialDensityCorrection_smooth (fun _ => κ) f contDiff_const hfs hfpos) 0
  have hWCap (i : ι) : ‖W₀ i‖ ≤ vmax*Wcap := by
    refine axialProfileMultiplier_opNorm_le_cap _ _ (mul_nonneg hvmax hWcap) (fun x => ?_)
    have he : αref i = v i*(fun _ => κ) := funext (fun _ => mul_comm _ _)
    unfold W
    rw [he,axialDensityCorrection_transverse_mul (hvt i),abs_mul]
    exact mul_le_mul (hvCap i x) (hWbase 0 le_rfl x) (abs_nonneg _) hvmax
  have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  obtain ⟨A₀,hA₀,hA₀Budget⟩ := exists_axialDerivativesBounded_of_smooth h₀ 4
  let C := (2:ℝ)^4*vmax*A₀+D₀
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hBaseS (i : ι) : SmoothPeriodicScalar (fun x => (αBase i x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (αBase i (torusProjection x) : ℂ))
    simpa only [αBase,Pi.add_apply,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul,Function.comp_apply]
      using ((hv i).mul h₀).add (hβ i)
  have hBaseBudget (i : ι) : AxialDerivativesBounded 4 C (αBase i) := by
    have hProduct := axialDerivativesBounded_mul_uniform 4 (hv i) h₀
      (axialBudget_of_transverse (hvt i) 4 hvmax (hvCap i)) hA₀Budget
    have hs : SmoothPeriodicScalar (fun x => (((v i*axialProfile a₀) x) : ℂ)) := by
      simp only [Pi.mul_apply,Complex.ofReal_mul]
      exact (hv i).mul h₀
    exact hProduct.add (hFastBudget i) hs (hβ i)
  obtain ⟨a',ha',K,hK,hData⟩ :=
    fixedAxialOptical_layered_common_bounds a₀ ha₀ hper hpos ha
  have hFast (i : ι) := hData (β i) (hβ i) hD₀ (hFastBudget i)
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := (hFast i).1
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) := (hFast i).2.1
  have hBase (i : ι) := hData (αBase i) (hBaseS i) hC (hBaseBudget i)
  have hEqBase (i : ι) : axialOpticalTransportedProfile Ch.ψ J (αBase i) = αref i+d i :=
    funext (fun x => ((fixedAxialOptical_separated_profile_and_correction
      a₀ ha₀ hper hpos (v i) (β i) (hvt i) (hv i) (hβ i)).2 x).1)
  have hBaseFloor (i : ι) : ∀ x, a' ≤ (αref i+d i) x := by
    rw [← hEqBase i]
    exact (hBase i).2.2.2.2 (hFloor i)
  have hBaseBudget' (i : ι) : AxialDerivativesBounded 4 (K*C) (αref i+d i) := by
    rw [← hEqBase i]
    exact (hBase i).2.2.1
  obtain ⟨η,hη,hOmit⟩ := eventually_omitsWithPotential_indexedLayered_of_shell_clearance
    l (fun _ => Ici 0) G hG hGsym hGpos hap₀ αref hRef hRefT ha' (mul_pos hκ hvmin)
    (mul_nonneg hK.le hC) (mul_nonneg hκ.le hvmax) (mul_nonneg hK.le hD₀) (mul_nonneg hK.le hD₀)
    (fun i x => mul_le_mul_of_nonneg_left (hvFloor i x) hκ.le) hRefBudget d U hds hUs
    (fun i => (hFast i).2.2.1) (fun i => (hFast i).2.2.2.1) hBaseFloor hBaseBudget'
    W₀ (fun i => axialProfileMultiplier_isSelfAdjoint (W i) (cW i)) (mul_nonneg hvmax hWcap) hWCap
    0 (by simp [IsSelfAdjoint]) (by simp)
    (hClear (fun i => Complex.continuous_re.comp (hds i).continuous)
      (fun i => Complex.continuous_re.comp (hUs i).continuous))
  let ε := min (a/2) (η/K)
  have hε : 0 < ε := lt_min (by positivity) (div_pos hη hK)
  have hεscale : K*ε ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  refine ⟨ε,hε,hOmit.mono ?_⟩
  intro i hi p hp hpb E _
  let α := αBase i+p
  by_cases hE : 0 ≤ E
  · let e := axialOpticalTransportedProfile Ch.ψ J p
    let w := axialDensityCorrection e f
    have hErr := hData p hp hε.le hpb
    have hes : SmoothPeriodicScalar (fun x => (e x : ℂ)) := hErr.1
    have hws : SmoothPeriodicScalar (fun x => (w x : ℂ)) := hErr.2.1
    have hEb : AxialDerivativesBounded 4 η e := fun n hn x => (hErr.2.2.1 n hn x).trans hεscale
    have hWb : AxialDerivativesBounded 2 η w := fun n hn x => (hErr.2.2.2.1 n hn x).trans hεscale
    obtain ⟨k,hk⟩ := hi e w hes hws hEb hWb E hE
    have hPhys := fixedAxialOptical_layered_perturbed_fibre a₀ ha₀ hper hpos
      (v i) (β i) p (hvt i) (hv i) (hβ i) hp G hG hGsym
    have hαeq : axialOpticalTransportedProfile Ch.ψ J α = αref i+(d i+e) := funext hPhys.1
    obtain ⟨hPot,hFibre⟩ := hPhys.2
    let cU : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
    let cw : Continuous w := Complex.continuous_re.comp hws.continuous
    have hOp : potentialOperator (W i+(U i+w)) hPot =
        W₀ i+(axialProfileMultiplier (U i) cU+axialProfileMultiplier w cw) := by
      calc
        _ = axialProfileMultiplier (W i+(U i+w)) ((cW i).add (cU.add cw)) :=
          potentialOperator_eq_axialProfileMultiplier _ hPot ((cW i).add (cU.add cw))
        _ = W₀ i+axialProfileMultiplier (U i+w) (cU.add cw) :=
          axialProfileMultiplier_add _ _ (cW i) (cU.add cw) ((cW i).add (cU.add cw))
        _ = _ := congrArg (fun Z => W₀ i+Z) (axialProfileMultiplier_add _ _ cU cw (cU.add cw))
    change ∀ k E, Present (stationaryField α G 0) k E ↔
      PresentWithPotential (stationaryField (axialOpticalTransportedProfile Ch.ψ J α) G 0)
        (potentialOperator (W i+(U i+w)) hPot) k E at hFibre
    rw [hαeq,hOp] at hFibre
    exact ⟨k,fun h => hk (by simpa only [add_zero] using (hFibre k E).mp h)⟩
  · have hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)) := by
      change ContDiff ℝ ∞ (fun x : Phase => (α (torusProjection x) : ℂ))
      simpa only [α,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using (hBaseS i).add hp
    have hαpos (x : Cell) : 0 < α x := by
      have hpFloor : -ε ≤ p x := (abs_le.mp (hpb 0 (by decide) x)).1
      have hεa : ε ≤ a/2 := min_le_left _ _
      change 0 < αBase i x+p x
      linarith only [hpFloor,hFloor i x,hεa,ha]
    have hc := stationaryField_continuous α G 0 (Complex.continuous_re.comp hαs.continuous) hG
    obtain ⟨b,hb,hell⟩ := (positiveField_iff_uniform hc).mp (stationaryField_positive α G 0 hαpos hGpos)
    exact ⟨0,fun h => hE (present_nonneg hb.le (continuous_boundedField hc) hell h)⟩

set_option maxHeartbeats 1700000 in
/-- Positivity of the raw base is required only eventually, so the geometric
floor can be proved on the same allowed range of indices as shell clearance. -/
theorem eventually_noFlatOn_indexedLayered_fixedOptical_of_eventual_floor
    {ι : Type*} (l : Filter ι)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t)
    (v : ι → Cell → ℝ) (hvt : ∀ i, TransverseFunction (v i))
    (hv : ∀ i, SmoothPeriodicScalar (fun x => (v i x : ℂ)))
    {vmin vmax : ℝ} (hvmin : 0 < vmin) (hvmax : 0 ≤ vmax)
    (hvFloor : ∀ i x, vmin ≤ v i x) (hvCap : ∀ i x, |v i x| ≤ vmax)
    (β : ι → Cell → ℝ) (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    {a D₀ : ℝ} (ha : 0 < a) (hD₀ : 0 ≤ D₀)
    (hFloor : ∀ᶠ i in l, ∀ x, a ≤ (v i*axialProfile a₀+β i) x)
    (hFastBudget : ∀ i, AxialDerivativesBounded 4 D₀ (β i))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hClear :
      let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let d (i : ι) := axialOpticalTransportedProfile Ch.ψ J (β i)
      let U (i : ι) := axialDensityCorrection (d i) (axialOpticalHalfDensity Ch.ψ J)
      ∀ (cd : ∀ i, Continuous (d i)) (cU : ∀ i, Continuous (U i))
        (cutoff : ℕ) {τ : ℝ}, 0 < τ →
        ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
        ∀ᶠ i in l, ∀ E : ℝ, 0 ≤ E → ∃ (b : TransversePhase) (ap : ℝ)
          (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
          let χ := finitePaddedShellProjection rows
            (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
          let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
            (axialProfileMultiplier (d i) (cd i)) (axialProfileMultiplier (U i) (cU i))
          ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField (v i*axialProfile a₀+β i+p) G 0) univ := by
  let Good := {i : ι // ∀ x, a ≤ (v i*axialProfile a₀+β i) x}
  let l' := l.comap (fun i : Good => i.val)
  obtain ⟨_,_,_,_,hData⟩ := fixedAxialOptical_layered_common_bounds a₀ ha₀ hper hpos ha
  have hFast (i : ι) := hData (β i) (hβ i) hD₀ (hFastBudget i)
  have hClearGood := hClear (fun i => Complex.continuous_re.comp (hFast i).1.continuous)
    (fun i => Complex.continuous_re.comp (hFast i).2.1.continuous)
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_indexedLayered_fixedOptical_of_shell_clearance
    l' a₀ ha₀ hper hpos (fun i => v i.val) (fun i => hvt i.val) (fun i => hv i.val)
    hvmin hvmax (fun i => hvFloor i.val) (fun i => hvCap i.val) (fun i => β i.val)
    (fun i => hβ i.val) ha hD₀ (fun i => i.property) (fun i => hFastBudget i.val)
    G hG hGsym hGpos hap₀ (by
      dsimp only
      intro _ _ cutoff τ hτ rows L δ hL hδ
      exact eventually_comap.mpr ((hClearGood cutoff hτ rows hL hδ).mono
        (fun i hi k hk => by subst i; exact hi)))
  exact ⟨ε,hε,((eventually_comap.mp hOmit).and hFloor).mono
    (fun i hi => hi.1 ⟨i,hi.2⟩ rfl)⟩

end PeriodicAcoustic.Class45
