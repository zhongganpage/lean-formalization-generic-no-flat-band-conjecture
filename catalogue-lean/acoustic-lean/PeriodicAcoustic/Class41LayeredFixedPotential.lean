import PeriodicAcoustic.Class41LayeredOpticalTolerance
import PeriodicAcoustic.Class41LayeredPerturbation
import PeriodicAcoustic.Class39OpticalFixedPotential
import PeriodicAcoustic.UniformBoundedPotentialAxial

/-! Fixed axial normalization with a bounded stationary potential. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical ContDiff Topology

namespace PeriodicAcoustic.Class41

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

private theorem densityCorrection_add
    (a b f : Cell → ℝ) (ha : SmoothPeriodicScalar (fun x => (a x : ℂ)))
    (hb : SmoothPeriodicScalar (fun x => (b x : ℂ))) :
    axialDensityCorrection (a + b) f = axialDensityCorrection a f + axialDensityCorrection b f := by
  have hs : SmoothPeriodicScalar (fun x => (((a + b) x) : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (((a + b) (torusProjection x)) : ℂ))
    simpa only [Pi.add_apply, Complex.ofReal_add, Function.comp_apply] using ha.add hb
  funext x
  have h := axialDensityCorrection_sub (a + b) a f hs ha x
  rw [add_sub_cancel_left] at h
  change axialDensityCorrection (a + b) f x = axialDensityCorrection a f x + axialDensityCorrection b f x
  linarith only [h]

set_option maxHeartbeats 3000000 in
/-- Transport the fixed optical clearance to the original layered
operator. A single radius and eventual set work for every smooth error
with that axial derivative budget. -/
theorem eventually_omitsWithPotential_layered_fixedOptical_of_shell_clearance
    {ι : Type*} (l : Filter ι) (S : ι → Set ℝ)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (v : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    {vmin : ℝ} (hvmin : 0 < vmin) (hvFloor : ∀ x, vmin ≤ v x)
    (β : ι → Cell → ℝ) (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    {a C D₀ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hD₀ : 0 ≤ D₀)
    (hFloor : ∀ i x, a ≤ (v*axialProfile a₀+β i) x)
    (hBudget : ∀ i, AxialDerivativesBounded 4 C (v*axialProfile a₀+β i))
    (hFastBudget : ∀ i, AxialDerivativesBounded 4 D₀ (β i))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (V : Cell → ℝ) (hV : BoundedPotential V) (hVt : TransverseFunction V)
    (hClear :
      let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
      let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
      let d (i : ι) := axialOpticalTransportedProfile Ch.ψ J (β i)
      let U (i : ι) := axialDensityCorrection (d i) (axialOpticalHalfDensity Ch.ψ J)
      ∀ (cd : ∀ i, Continuous (d i)) (cU : ∀ i, Continuous (U i))
        (cutoff : ℕ) {τ : ℝ}, 0 < τ →
        ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
        ∀ᶠ i in l, ∀ E ∈ S i, ∃ (b : TransversePhase) (ap : ℝ)
          (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
          let χ := finitePaddedShellProjection rows
            (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
          let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
            (axialProfileMultiplier (d i) (cd i)) (axialProfileMultiplier (U i) (cU i))
          ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      ∀ E ∈ S i, ∃ k : Phase,
        ¬ PresentWithPotential (stationaryField (v*axialProfile a₀+β i+p) G 0)
          (potentialOperator V hV) k E := by
  let Ch := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity Ch.ψ J
  let κ := 1/opticalLength a₀ (fun _ => 1)^2
  let αref (x : Cell) := κ*v x
  let αBase (i : ι) := v*axialProfile a₀+β i
  let d (i : ι) := axialOpticalTransportedProfile Ch.ψ J (β i)
  let U (i : ι) := axialDensityCorrection (d i) f
  let W := axialDensityCorrection αref f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth Ch.ψ Ch.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos Ch.ψ J hJpos
  have hκ : 0 < κ := one_div_pos.mpr (sq_pos_of_pos
    (opticalLength_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)))
  have hRef : SmoothPeriodicScalar (fun x => (αref x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (αref (torusProjection x) : ℂ))
    simpa only [αref,Complex.ofReal_mul,Function.comp_apply] using
      (contDiff_const (c := (κ:ℂ))).mul hv
  have hRefT : TransverseFunction αref := fun x y hxy => congrArg (fun r => κ*r) (hvt x y hxy)
  have hWS := axialDensityCorrection_smooth αref f hRef hfs hfpos
  let cW : Continuous W := Complex.continuous_re.comp hWS.continuous
  have hBaseS (i : ι) : SmoothPeriodicScalar (fun x => (αBase i x : ℂ)) := by
    have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
    change ContDiff ℝ ∞ (fun x : Phase => (αBase i (torusProjection x) : ℂ))
    simpa only [αBase,Pi.add_apply,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul,Function.comp_apply]
      using (hv.mul h₀).add (hβ i)
  obtain ⟨a',ha',K,hK,hData⟩ :=
    fixedAxialOptical_layered_common_bounds a₀ ha₀ hper hpos (show 0 < a/2 by positivity)
  have hFast (i : ι) := hData (β i) (hβ i) hD₀ (hFastBudget i)
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := (hFast i).1
  have hUs (i : ι) : SmoothPeriodicScalar (fun x => (U i x : ℂ)) := (hFast i).2.1
  let W₀ := axialProfileMultiplier W cW
  obtain ⟨Ar,hAr,hRbudget⟩ := exists_axialDerivativesBounded_of_smooth hRef 1
  obtain ⟨ε',hε',homit⟩ := exists_layeredOptical_perturbation_radius l S G hG hGsym hGpos
    hap₀ αref hRef hRefT ha' (mul_pos hκ hvmin)
    (show 0 ≤ K*(C+1) by positivity) hAr (mul_nonneg hK.le hD₀) (mul_nonneg hK.le hD₀)
    (fun x => mul_le_mul_of_nonneg_left (hvFloor x) hκ.le) hRbudget d U hds hUs
    (fun i => (hFast i).2.2.1) (fun i => (hFast i).2.2.2.1)
    W₀ (potentialOperator V hV) (axialProfileMultiplier_isSelfAdjoint W cW)
    (potentialOperator_isSelfAdjoint V hV) (transversePotential_commutes_axial V hV hVt)
    (hClear (fun i => Complex.continuous_re.comp (hds i).continuous)
      (fun i => Complex.continuous_re.comp (hUs i).continuous))
  let ε := min 1 (min (a/2) (ε'/K))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (div_pos hε' hK))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεa : ε ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεscale : K*ε ≤ ε' := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,?_⟩
  let P (_ : ι) (p : Cell → ℝ) :=
    SmoothPeriodicScalar (fun x => (p x : ℂ)) ∧ AxialDerivativesBounded 4 ε p
  let Q (i : ι) (p : Cell → ℝ) := ∀ E ∈ S i, ∃ k : Phase,
    ¬ PresentWithPotential (stationaryField (αBase i+p) G 0) (potentialOperator V hV) k E
  have hDefault (i : ι) : ∃ p, P i p := by
    have hzero (n : ℕ) : (realCoordinateDeriv 0)^[n] (0 : Cell → ℝ) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply',ih]
        funext x
        exact deriv_const _ _
    refine ⟨0,?_,fun n _ x => ?_⟩
    · change ContDiff ℝ ∞ (fun x : Phase => ((0 : Cell → ℝ) (torusProjection x) : ℂ))
      simpa only [Pi.zero_apply,Complex.ofReal_zero] using
        (contDiff_const (c := (0:ℂ)) : ContDiff ℝ ∞ (fun _ : Phase => (0:ℂ)))
    · rw [hzero n,Pi.zero_apply,abs_zero]
      exact hε.le
  let initial (i : ι) : {p : Cell → ℝ // P i p} :=
    ⟨(hDefault i).choose,(hDefault i).choose_spec⟩
  refine (eventually_forall_of_eventually_all_selections l initial (fun i p => Q i p.val) ?_).mono ?_
  swap
  · intro i hi p hp hb
    exact hi ⟨p,hp,hb⟩
  intro c
  let p (i : ι) := (c i).val
  have hp (i : ι) : P i (p i) := (c i).property
  let α (i : ι) := αBase i+p i
  let A (i : ι) := axialOpticalTransportedProfile Ch.ψ J (α i)
  let e (i : ι) := axialOpticalTransportedProfile Ch.ψ J (p i)
  let w (i : ι) := axialDensityCorrection (e i) f
  have hαs (i : ι) : SmoothPeriodicScalar (fun x => (α i x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (α i (torusProjection x) : ℂ))
    simpa only [α,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using
      (hBaseS i).add (hp i).1
  have hαFloor (i : ι) (x : Cell) : a/2 ≤ α i x := by
    have hx := (abs_le.mp ((hp i).2 0 (by decide) x)).1
    change -ε ≤ p i x at hx
    change a/2 ≤ αBase i x+p i x
    linarith only [hFloor i x,hx,hεa]
  have hαBudget (i : ι) := (hBudget i).add (hp i).2 (hBaseS i) (hp i).1
  have hA (i : ι) := hData (α i) (hαs i) (add_nonneg hC hε.le) (hαBudget i)
  have hO (i : ι) := hData (p i) (hp i).1 hε.le (hp i).2
  have hes (i : ι) : SmoothPeriodicScalar (fun x => (e i x : ℂ)) := (hO i).1
  have hws (i : ι) : SmoothPeriodicScalar (fun x => (w i x : ℂ)) := (hO i).2.1
  have hPhys (i : ι) := fixedAxialOptical_layered_perturbed_fibre a₀ ha₀ hper hpos
    v (β i) (p i) hvt hv (hβ i) (hp i).1 G hG hGsym
  have hAb (i : ι) : AxialDerivativesBounded 4 (K*(C+1)) (A i) := by
    intro n hn x
    exact ((hA i).2.2.1 n hn x).trans (mul_le_mul_of_nonneg_left (add_le_add_right hε₁ C) hK.le)
  have hEb (i : ι) : AxialDerivativesBounded 4 ε' (e i) :=
    fun n hn x => ((hO i).2.2.1 n hn x).trans hεscale
  have hWb (i : ι) : AxialDerivativesBounded 2 ε' (w i) :=
    fun n hn x => ((hO i).2.2.2.1 n hn x).trans hεscale
  filter_upwards [homit A e w (fun i => (hA i).1) hes hws (fun i => (hPhys i).1)
    (fun i => (hA i).2.2.2.2 (hαFloor i)) hAb hEb hWb] with i hi
  intro E hE
  obtain ⟨k,hk⟩ := hi E hE
  have hαeq : A i = αref+(d i+e i) := funext (hPhys i).1
  have hDeq : axialDensityCorrection (A i) f = W+(U i+w i) := by
    rw [hαeq]
    unfold W U w
    have hsum : SmoothPeriodicScalar (fun x => (((d i+e i) x) : ℂ)) := by
      change ContDiff ℝ ∞ (fun x : Phase => (((d i+e i) (torusProjection x)) : ℂ))
      simpa only [Pi.add_apply, Complex.ofReal_add, Function.comp_apply] using (hds i).add (hes i)
    rw [densityCorrection_add αref (d i+e i) f hRef hsum,
      densityCorrection_add (d i) (e i) f (hds i) (hes i)]
  have hEquiv := fixedAxialOptical_presentWithPotential_iff a₀ ha₀ hper hpos (α i)
    (hαs i) G hG hGsym V hV hVt
  change ∃ hPot : BoundedPotential (axialDensityCorrection (A i) f), ∀ k E,
    PresentWithPotential (stationaryField (α i) G 0) (potentialOperator V hV) k E ↔
      PresentWithPotential (stationaryField (A i) G 0)
        (potentialOperator (axialDensityCorrection (A i) f) hPot+potentialOperator V hV) k E at hEquiv
  rw [hDeq] at hEquiv
  obtain ⟨hPot,hEq⟩ := hEquiv
  let cU : Continuous (U i) := Complex.continuous_re.comp (hUs i).continuous
  let cw : Continuous (w i) := Complex.continuous_re.comp (hws i).continuous
  have hOp : potentialOperator (W+(U i+w i)) hPot =
      W₀+(axialProfileMultiplier (U i) cU+axialProfileMultiplier (w i) cw) := by
    calc
      _ = axialProfileMultiplier (W+(U i+w i)) (cW.add (cU.add cw)) :=
        potentialOperator_eq_axialProfileMultiplier _ hPot (cW.add (cU.add cw))
      _ = W₀+axialProfileMultiplier (U i+w i) (cU.add cw) :=
        axialProfileMultiplier_add W (U i+w i) cW (cU.add cw) (cW.add (cU.add cw))
      _ = _ := congrArg (fun Z => W₀+Z)
        (axialProfileMultiplier_add (U i) (w i) cU cw (cU.add cw))
  rw [hOp] at hEq
  exact ⟨k,fun h => hk ((hEq k E).mp h)⟩

end PeriodicAcoustic.Class41
