import PeriodicAcoustic.Class41LayeredAxialOptical
import PeriodicAcoustic.Class39ConstantTransverseSmallError
import PeriodicAcoustic.Class39OpticalOmissionTransfer

/-! Fixed-chart bounds and exact fibre transport for the layered
reference, including an arbitrary small extra axial perturbation. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class41

open Class35 Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

theorem fixedAxialOptical_layered_common_bounds
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) {a : ℝ} (ha : 0 < a) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    ∃ a' > 0, ∃ K > 0, ∀ (u : Cell → ℝ)
      (_hu : SmoothPeriodicScalar (fun x => (u x : ℂ))) {B : ℝ}, 0 ≤ B →
      AxialDerivativesBounded 4 B u →
      let d := axialOpticalTransportedProfile D.ψ J u
      let W := axialDensityCorrection d f
      SmoothPeriodicScalar (fun x => (d x : ℂ)) ∧
      SmoothPeriodicScalar (fun x => (W x : ℂ)) ∧
      AxialDerivativesBounded 4 (K*B) d ∧ AxialDerivativesBounded 2 (K*B) W ∧
      ((∀ x, a ≤ u x) → ∀ x, a' ≤ d x) := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hjpos := opticalJacobian_pos a₀ (fun _ => 1) ha₀.continuous continuous_const hpos
    (fun _ => zero_lt_one)
  have hJlift := axialProfile_lift j hjper
  have hJs := axialProfile_smooth j hjper hjs
  have hJsm : SmoothPeriodicScalar (fun x => (J x : ℂ)) := Complex.ofRealCLM.contDiff.comp hJs
  have hJpos := axialProfile_positive j hjpos
  have hfs := axialOpticalHalfDensity_smooth D.ψ D.smooth_inverse J hJs hJpos
  have hfpos := axialOpticalHalfDensity_pos D.ψ J hJpos
  obtain ⟨a',ha',hFloor⟩ := exists_axialOpticalTransportedProfile_common_floor D.ψ J
    (Complex.continuous_re.comp hJsm.continuous) hJpos ha
  obtain ⟨T,hT,hTransport⟩ := axialOpticalTransportedProfile_axialDerivativesBounded D hJlift hjpos hJsm 4
  obtain ⟨P,hP,hCorrection⟩ := axialDensityCorrection_axialDerivativesBounded 2 f hfs hfpos
  let K := 1+T+P*T
  refine ⟨a',ha',K,by dsimp only [K]; positivity,?_⟩
  intro u hu B hB hbudget
  let d := axialOpticalTransportedProfile D.ψ J u
  have hds := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J u hJs hu
  have hd : AxialDerivativesBounded 4 (T*B) d := hTransport u hu hB hbudget
  have hd3 : AxialDerivativesBounded 3 (T*B) d :=
    fun n hn => hd n (hn.trans (by decide))
  have hW := hCorrection d hds (mul_nonneg hT hB) hd3
  have hTK : T ≤ K := by
    dsimp only [K]
    linarith only [mul_nonneg hP hT]
  have hPK : P*T ≤ K := by dsimp only [K]; linarith only [hT]
  refine ⟨hds,axialDensityCorrection_smooth d f hds hfs hfpos,?_,?_,hFloor u⟩
  · intro n hn x
    exact (hd n hn x).trans (mul_le_mul_of_nonneg_right hTK hB)
  · intro n hn x
    rw [← mul_assoc] at hW
    exact (hW n hn x).trans (mul_le_mul_of_nonneg_right hPK hB)

theorem fixedAxialOptical_layered_perturbed_fibre
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (hpos : ∀ t, 0 < a₀ t) (v β p : Cell → ℝ) (hvt : TransverseFunction v)
    (hv : SmoothPeriodicScalar (fun x => (v x : ℂ)))
    (hβ : SmoothPeriodicScalar (fun x => (β x : ℂ)))
    (hp : SmoothPeriodicScalar (fun x => (p x : ℂ)))
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous (fun y => G y i j)) (hGsym : ∀ y i j, G y i j = G y j i) :
    let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
    let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
    let f := axialOpticalHalfDensity D.ψ J
    let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
    let α := (v*axialProfile a₀+β)+p
    let A := axialOpticalTransportedProfile D.ψ J α
    let d := axialOpticalTransportedProfile D.ψ J β
    let e := axialOpticalTransportedProfile D.ψ J p
    let W := axialDensityCorrection (fun x => κ*v x) f
    let U := axialDensityCorrection d f
    let w := axialDensityCorrection e f
    (∀ x, A x = κ*v x+(d x+e x)) ∧
    ∃ hW : BoundedPotential (W+(U+w)), ∀ (k : Phase) (E : ℝ),
      Present (stationaryField α G 0) k E ↔
        PresentWithPotential (stationaryField A G 0) (potentialOperator (W+(U+w)) hW) k E := by
  dsimp only
  let D := fixedAxialOpticalDisplacement a₀ ha₀ hper hpos
  let j := opticalJacobian a₀ (fun _ => 1)
  let J := axialProfile j
  let f := axialOpticalHalfDensity D.ψ J
  let κ := (1/opticalLength a₀ (fun _ => 1)^2 : ℝ)
  let d := axialOpticalTransportedProfile D.ψ J β
  let e := axialOpticalTransportedProfile D.ψ J p
  let A₀ := axialOpticalTransportedProfile D.ψ J (v*axialProfile a₀+β)
  let α := (v*axialProfile a₀+β)+p
  let A := axialOpticalTransportedProfile D.ψ J α
  let W := axialDensityCorrection (fun x => κ*v x) f
  let U := axialDensityCorrection d f
  let w := axialDensityCorrection e f
  have hReference : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hBase : SmoothPeriodicScalar (fun x => (((v*axialProfile a₀+β) x) : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (((v*axialProfile a₀+β) (torusProjection x)) : ℂ))
    simpa only [Pi.add_apply,Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul,Function.comp_apply]
      using (hv.mul hReference).add hβ
  have hα : SmoothPeriodicScalar (fun x => (α x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (α (torusProjection x) : ℂ))
    simpa only [α,Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using hBase.add hp
  have hjper := opticalJacobian_periodic a₀ (fun _ => 1) hper (fun _ => rfl)
  have hjs := opticalJacobian_smooth a₀ (fun _ => 1) ha₀ contDiff_const hpos (fun _ => zero_lt_one)
  have hJs := axialProfile_smooth j hjper hjs
  have hAs := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J α hJs hα
  have hA₀s := axialOpticalTransportedProfile_smooth D.ψ D.smooth_inverse J (v*axialProfile a₀+β) hJs hBase
  have hSplit := (fixedAxialOptical_separated_profile_and_correction a₀ ha₀ hper hpos v β hvt hv hβ).2
  have hAdd : A = A₀+e := by
    funext x
    simp only [A,A₀,e,α,axialOpticalTransportedProfile,Pi.add_apply,mul_add]
  refine ⟨fun x => ?_,?_⟩
  · change A x = κ*v x+(d x+e x)
    have hBaseEq : A₀ x = κ*v x+d x := (hSplit x).1
    rw [hAdd,Pi.add_apply,hBaseEq,add_assoc]
  have hWsplit : axialDensityCorrection A f = W+(U+w) := by
    have he : A-A₀ = e := by rw [hAdd,add_sub_cancel_left]
    funext x
    have hd := axialDensityCorrection_sub A A₀ f hAs hA₀s x
    rw [he] at hd
    change w x = axialDensityCorrection A f x-axialDensityCorrection A₀ f x at hd
    have hδ := (hSplit x).2
    change axialDensityCorrection A₀ f x = v x*axialDensityCorrection (fun _ => κ) f x+U x at hδ
    have hRef : W x = v x*axialDensityCorrection (fun _ => κ) f x := by
      have heq : (fun y => κ*v y) = v*(fun _ => κ) := funext fun y => mul_comm _ _
      change axialDensityCorrection (fun y => κ*v y) f x = _
      rw [heq]
      exact axialDensityCorrection_transverse_mul hvt (fun _ => κ) f x
    change axialDensityCorrection A f x = W x+(U x+w x)
    linarith only [hd,hδ,hRef]
  have hEquiv := fixedAxialOptical_present_iff a₀ ha₀ hper hpos α hα G hG hGsym
  change ∃ hW : BoundedPotential (axialDensityCorrection A f), ∀ k E,
    Present (stationaryField α G 0) k E ↔
    PresentWithPotential (stationaryField A G 0) (potentialOperator (axialDensityCorrection A f) hW) k E at hEquiv
  rw [hWsplit] at hEquiv
  exact hEquiv

/-- A uniformly elliptic physical family needs an omission construction
only on nonnegative energies. -/
theorem eventually_noFlatOn_univ_of_nonnegative
    {ι : Type*} (l : Filter ι) (A : ι → Field) {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i, BoundedField (A i)) (hEll : ∀ᶠ i in l, RealElliptic (A i) a)
    (hOmit : ∀ᶠ i in l, NoFlatOn (A i) (Ici 0)) :
    ∀ᶠ i in l, NoFlatOn (A i) univ := by
  filter_upwards [hEll,hOmit] with i hi h
  intro E _
  by_cases hE : 0 ≤ E
  · exact h E hE
  · exact ⟨0,fun hp => hE (present_nonneg ha (hA i) hi hp)⟩

end PeriodicAcoustic.Class41

