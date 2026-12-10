import PeriodicAcoustic.Class40OpticalPerturbation
import PeriodicAcoustic.Class40OpticalZeroMean
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! The zero-slope high-energy bound in the original axial coordinates.
One energy cutoff works for every perturbation in the specified ball. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class40

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 2400000 in
theorem exists_highEnergy_smallError_of_constant_transverse
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α)
    (V : Cell → ℝ) (hV : BoundedPotential V) (htrans : TransverseFunction V) :
    ∃ ε > 0, ∀ᶠ E : ℝ in atTop, ∀ (p : Cell → ℝ),
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α+p) (fun _ => C) 0) (potentialOperator V hV) k E := by
  let a₀ := transverseHaarReference α
  have ha₀ : ContDiff ℝ ∞ a₀ := transverseHaarReference_smooth α hα
  have hper : Function.Periodic a₀ 1 := transverseHaarReference_periodic α
  have hpos (t : ℝ) : 0 < a₀ t := ha.trans_le
    (transverseHaarReference_lower α (Complex.continuous_re.comp hα.continuous) hFloor t)
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let f := axialOpticalHalfDensity D.ψ J
  let A := axialOpticalTransportedProfile D.ψ J α
  let β := α-axialProfile a₀
  let d := axialOpticalTransportedProfile D.ψ J β
  let W₀ := axialDensityCorrection (fun _ => κ) f
  let U := axialDensityCorrection d f
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hjs
  have hJsm : SmoothPeriodicScalar (fun x => (J x : ℂ)) := Complex.ofRealCLM.contDiff.comp hJs
  have hJp := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJp
  have hfp := axialOpticalHalfDensity_pos D.ψ J hJp
  have hκ : 0 < κ := one_div_pos.mpr (sq_pos_of_pos
    (opticalLength_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos (fun _ => zero_lt_one)))
  have hRef : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)) := by
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact hα.sub hRef
  have hAs : SmoothPeriodicScalar (fun x => (A x : ℂ)) :=
    axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJs hα
  have hds : SmoothPeriodicScalar (fun x => (d x : ℂ)) :=
    axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J β hJs hβ
  have hUs : SmoothPeriodicScalar (fun x => (U x : ℂ)) := axialDensityCorrection_smooth d f hds hfs hfp
  have hW₀s : SmoothPeriodicScalar (fun x => (W₀ x : ℂ)) :=
    axialDensityCorrection_smooth _ f contDiff_const hfs hfp
  obtain ⟨a',ha',hPos⟩ := exists_axialOpticalTransportedProfile_common_floor D.ψ J
    (Complex.continuous_re.comp hJsm.continuous) hJp (show 0 < a/2 by positivity)
  obtain ⟨K,hK,hTransport⟩ := axialOpticalTransportedProfile_axialDerivativesBounded D hJlift hjpos hJsm 4
  obtain ⟨P,hP,hCorrection⟩ := axialDensityCorrection_axialDerivativesBounded 2 f hfs hfp
  obtain ⟨B₀,hB₀,hRefBudget⟩ := exists_axialDerivativesBounded_of_smooth hRef 4
  let cap := K*(B+B₀)
  have hcap : 0 ≤ cap := by unfold cap; positivity
  have hdx : AxialDerivativesBounded 4 cap d :=
    hTransport β hβ (add_nonneg hB hB₀) (hBudget.sub hRefBudget hα hRef)
  have hUx : AxialDerivativesBounded 2 (P*cap) U :=
    hCorrection d hds hcap (fun n hn => hdx n (hn.trans (by decide)))
  have hFourier (n : ℤ) : axialProfileCoeff d (Fin.cases n 0) = 0 ∧
      axialProfileCoeff U (Fin.cases n 0) = 0 :=
    fixedAxialOptical_haarReference_zero_transverse α hα hpos n
  let cw₀ : Continuous W₀ := Complex.continuous_re.comp hW₀s.continuous
  let W := axialProfileMultiplier W₀ cw₀
  let Z := potentialOperator V hV
  obtain ⟨ε',hε',homit⟩ := exists_highEnergy_optical_perturbation_radius C hCsym hc₀ hC ha' hκ
    (show 0 ≤ K*(B+1) by positivity) (mul_nonneg hP hcap) d U hds hUs hdx hUx
    (fun n => (hFourier n).1) (fun n => (hFourier n).2)
    W Z (axialProfileMultiplier_isSelfAdjoint W₀ cw₀) (potentialOperator_isSelfAdjoint V hV)
    (transversePotential_commutes_axial V hV htrans)
  let ε := min 1 (min (a/2) (ε'/(1+K+P*K)))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεa : ε ≤ a/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεScale : ε*(1+K+P*K) ≤ ε' := by
    apply (le_div_iff₀ (show 0 < 1+K+P*K by positivity)).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hεK : K*ε ≤ ε' := by nlinarith only [hεScale,hε.le,mul_nonneg (mul_nonneg hP hK) hε.le]
  have hεP : P*(K*ε) ≤ ε' := by nlinarith only [hεScale,hε.le,mul_nonneg hK hε.le]
  refine ⟨ε,hε,?_⟩
  filter_upwards [homit] with E hE
  intro p hp hb
  let α' := α+p
  let A' := axialOpticalTransportedProfile D.ψ J α'
  let e := axialOpticalTransportedProfile D.ψ J p
  let w := axialDensityCorrection e f
  have hα's : SmoothPeriodicScalar (fun x => (α' x : ℂ)) := by
    simp only [α',Pi.add_apply,Complex.ofReal_add]
    exact hα.add hp
  have hA's := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α' hJs hα's
  have hes := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J p hJs hp
  have hws := axialDensityCorrection_smooth e f hes hfs hfp
  have hAp (x : Cell) : a/2 ≤ α' x := by
    have hpx := (abs_le.mp (hb 0 (by decide) x)).1
    change -ε ≤ p x at hpx
    dsimp only [α',Pi.add_apply]
    linarith only [hpx,hFloor x,hεa]
  have hAbounds : AxialDerivativesBounded 4 (K*(B+1)) A' := by
    intro n hn x
    exact (hTransport α' hα's (add_nonneg hB hε.le)
      (hBudget.add hb hα hp) n hn x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hε₁) hK)
  have heBounds : AxialDerivativesBounded 4 (K*ε) e := hTransport p hp hε.le hb
  have heSmall : AxialDerivativesBounded 4 ε' e := fun n hn x => (heBounds n hn x).trans hεK
  have hwSmall : AxialDerivativesBounded 2 ε' w := by
    intro n hn x
    have he₃ : AxialDerivativesBounded 3 (K*ε) e := fun m hm => heBounds m (hm.trans (by decide))
    exact (hCorrection e hes (mul_nonneg hK hε.le) he₃ n hn x).trans hεP
  have hAdd : A' = A+e := by
    funext x
    simp only [A',A,e,α',axialOpticalTransportedProfile,Pi.add_apply,mul_add]
  have hBase (x : Cell) : A x = κ+d x ∧ axialDensityCorrection A f x = W₀ x+U x :=
    (fixedAxialOptical_correction_split a₀ ha₀ hper hpos α hα).2 x
  have hSplit (x : Cell) : A' x = κ+(d x+e x) := by
    rw [hAdd,Pi.add_apply,(hBase x).1,add_assoc]
  let Popt : OpticalHighEnergyPerturbation d a' κ (K*(B+1)) ε' :=
    ⟨A',e,w,hA's,hes,hws,hSplit,hPos α' hAp,hAbounds,heSmall,hwSmall⟩
  obtain ⟨k,hk⟩ := hE Popt
  obtain ⟨hCorr,hCorrEq⟩ := fixedAxialOptical_presentWithPotential_iff a₀ ha₀ hper hpos α' hα's
    (fun _ => C) (fun _ _ => continuous_const) (fun _ => hCsym) V hV htrans
  have hSplitW : axialDensityCorrection A' f = W₀+(U+w) := by
    have hδ : A'-A = e := by rw [hAdd,add_sub_cancel_left]
    funext x
    have hsub := axialDensityCorrection_sub A' A f hA's hAs x
    rw [hδ] at hsub
    change axialDensityCorrection A' f x = W₀ x+(U x+w x)
    change w x = axialDensityCorrection A' f x-axialDensityCorrection A f x at hsub
    linarith only [(hBase x).2,hsub]
  let cU : Continuous U := Complex.continuous_re.comp hUs.continuous
  let cw : Continuous w := Complex.continuous_re.comp hws.continuous
  have hPot (hV' : BoundedPotential (W₀+(U+w))) :
      potentialOperator (W₀+(U+w)) hV' = W+(axialProfileMultiplier U cU+axialProfileMultiplier w cw) := by
    calc
      _ = axialProfileMultiplier (W₀+(U+w)) (cw₀.add (cU.add cw)) :=
        potentialOperator_eq_axialProfileMultiplier _ hV' (cw₀.add (cU.add cw))
      _ = W+axialProfileMultiplier (U+w) (cU.add cw) :=
        axialProfileMultiplier_add W₀ (U+w) cw₀ (cU.add cw) (cw₀.add (cU.add cw))
      _ = _ := congrArg (fun Q => W+Q) (axialProfileMultiplier_add U w cU cw (cU.add cw))
  refine ⟨k,fun hv => hk ?_⟩
  have hExact : ∃ hV' : BoundedPotential (axialDensityCorrection A' f),
      PresentWithPotential (stationaryField A' (fun _ => C) 0)
        (potentialOperator (axialDensityCorrection A' f) hV'+Z) k E :=
    ⟨hCorr,(hCorrEq k E).mp hv⟩
  rw [hSplitW] at hExact
  obtain ⟨hV',hState⟩ := hExact
  rwa [hPot hV'] at hState

/-- The pure divergence operator with no closed slope has a high-energy
no-flat cutoff that is uniform in a ball in the four-derivative axial norm. -/
theorem exists_highEnergy_smallError_noFlatOn_of_constant_transverse
    (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : Cell → ℝ) (hα : SmoothPeriodicScalar (fun x => (α x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hFloor : ∀ x, a ≤ α x) (hBudget : AxialDerivativesBounded 4 B α) :
    ∃ ε > 0, ∃ M : ℝ, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField (α+p) (fun _ => C) 0) (Ici M) := by
  let V : Cell → ℝ := 0
  let hV := continuous_boundedPotential (show Continuous V from continuous_const)
  have hz : potentialOperator V hV = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply MeasureTheory.Lp.ext
    filter_upwards [potentialOperator_ae V hV u,MeasureTheory.Lp.coeFn_zero (α := Cell) (E := ℂ)
      (p := 2) (μ := MeasureTheory.volume)] with x hVx hx
    simp only [zero_apply,hVx,V,Pi.zero_apply,Complex.ofReal_zero,zero_mul]
    exact hx.symm
  obtain ⟨ε,hε,hTail⟩ := exists_highEnergy_smallError_of_constant_transverse
    C hCsym hc₀ hC α hα ha hB hFloor hBudget V hV (fun _ _ _ => rfl)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  refine ⟨ε,hε,M,fun p hp hb E hE => ?_⟩
  obtain ⟨k,hk⟩ := hM E hE p hp hb
  refine ⟨k,fun h => hk ?_⟩
  rw [hz,presentWithPotential_zero]
  exact h

end PeriodicAcoustic.Class40
