import PeriodicAcoustic.Class42HaarOpticalTransport
import PeriodicAcoustic.Class42UniformHaarOpticalBudgets
import PeriodicAcoustic.Class42UniformDensityCorrection

/-! Uniform high-energy omission for the zero-slope normal form. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace PeriodicAcoustic.Class42

open Class35 Class37 Class39 Class40 Class43

private theorem axialConstant_budget (N : ℕ) {A r : ℝ} (hA : 0 ≤ A) (hr : |r| ≤ A) :
    AxialDerivativesBounded N A (fun _ => r) := by
  have he (n : ℕ) : (realCoordinateDeriv 0)^[n+1] (fun _ : Cell => r) = 0 := by
    induction n with
    | zero =>
      change realCoordinateDeriv 0 (fun _ => r) = 0
      funext y
      exact deriv_const _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      funext y
      exact deriv_const _ _
  intro n _ x
  cases n with
  | zero => exact hr
  | succ n =>
    rw [he n,Pi.zero_apply,abs_zero]
    exact hA

set_option maxHeartbeats 4000000 in
/-- A common original floor and four axial derivative bounds suffice
for one high-energy cutoff across an arbitrary family of axial
coefficients with constant transverse metric and zero closed slope. -/
theorem eventually_uniform_highEnergy_omission_of_zero_slope
    {ι : Type*} (C : Matrix (Fin 2) (Fin 2) ℝ) (hCsym : ∀ i j, C i j = C j i)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hC : ∀ x : TransversePhase, c₀*(x 0^2+x 1^2) ≤ transverseQuadratic C x)
    (α : ι → Cell → ℝ) (hα : ∀ i, SmoothPeriodicScalar (fun x => (α i x : ℂ)))
    {a B : ℝ} (ha : 0 < a) (haB : a ≤ B)
    (hFloor : ∀ i x, a ≤ α i x) (hBudget : ∀ i, AxialDerivativesBounded 4 B (α i))
    (V : Cell → ℝ) (hV : BoundedPotential V) (hVt : TransverseFunction V) :
    ∀ᶠ E : ℝ in atTop, ∀ i,
      ∃ k : Phase, ¬ PresentWithPotential (stationaryField (α i) (fun _ => C) 0)
        (potentialOperator V hV) k E := by
  refine eventually_uniform_highEnergy_omission_of_haarOpticalBudgets C hCsym hc₀ hC
    α hα ha haB hFloor hBudget V hV hVt ?_
  let a₀ (i : ι) := transverseHaarReference (α i)
  let ha₀ (i : ι) := transverseHaarReference_smooth (α i) (hα i)
  let hper (i : ι) := transverseHaarReference_periodic (α i)
  have hpos (i : ι) (t : ℝ) : 0 < a₀ i t := ha.trans_le
    (transverseHaarReference_lower (α i) (Complex.continuous_re.comp (hα i).continuous) (hFloor i) t)
  let T (i : ι) := fixedAxialOpticalDisplacement (a₀ i) (ha₀ i) (hper i) (hpos i)
  let J (i : ι) := axialProfile (opticalJacobian (a₀ i) (fun _ => 1))
  let f (i : ι) := axialOpticalHalfDensity (T i).ψ (J i)
  let κ (i : ι) := 1/(opticalLength (a₀ i) (fun _ => 1))^2
  let A (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (α i)
  let β (i : ι) := α i-axialProfile (a₀ i)
  let d (i : ι) := axialOpticalTransportedProfile (T i).ψ (J i) (β i)
  let U (i : ι) := axialDensityCorrection (d i) (f i)
  let W (i : ι) := axialDensityCorrection (fun _ => κ i) (f i)
  have hB : 0 < B := ha.trans_le haB
  let K := haarOpticalPullbackBudget a B 4 2
  let Am := max 0 (K*B)
  let Dm := max B (K*(B+B))
  let Fm := haarOpticalPullbackBudget a B 4 (-(1/2))
  let m := Real.sqrt ((haarOpticalJacobianPowerBudget a B 4 1+1)⁻¹)
  let Um := max 0 ((2:ℝ)^2 * (2*((2:ℝ)^2*Dm*Fm)) * axialPositivePowerBudget m Fm 2 (-1))
  change ∃ a' > 0, ∃ Amax ≥ 0, ∃ Dmax ≥ 0, ∃ Umax ≥ 0, ∃ Wmax ≥ 0,
    (∀ i x, a' ≤ A i x) ∧ (∀ i, AxialDerivativesBounded 4 Amax (A i)) ∧
    (∀ i, AxialDerivativesBounded 4 Dmax (d i)) ∧ (∀ i, AxialDerivativesBounded 2 Umax (U i)) ∧
    (∀ i x, |W i x| ≤ Wmax)
  have hβ (i : ι) : SmoothPeriodicScalar (fun x => (β i x : ℂ)) := by
    have hRef : SmoothPeriodicScalar (fun x => (axialProfile (a₀ i) x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth (a₀ i) (hper i) (ha₀ i))
    simp only [β,Pi.sub_apply,Complex.ofReal_sub]
    exact (hα i).sub hRef
  have hβB (i : ι) : AxialDerivativesBounded 4 (B+B) (β i) :=
    (hBudget i).sub (axialDerivativesBounded_transverseHaarReference (hα i) (hBudget i)) (hα i)
      (Complex.ofRealCLM.contDiff.comp (axialProfile_smooth (a₀ i) (hper i) (ha₀ i)))
  have hSub (i : ι) (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
      {M : ℝ} (hM : AxialDerivativesBounded 4 M u) :
      AxialDerivativesBounded 4 (K*M) (axialOpticalTransportedProfile (T i).ψ (J i) u) :=
    fixedAxialOptical_haarReference_transportedProfile_uniform
      (hα i) ha (hFloor i) (hBudget i) (hpos i) hu hM
  have hAb (i : ι) : AxialDerivativesBounded 4 Am (A i) :=
    fun n hn x => (hSub i (α i) (hα i) (hBudget i) n hn x).trans (le_max_right _ _)
  have hDb (i : ι) : AxialDerivativesBounded 4 Dm (d i) :=
    fun n hn x => (hSub i (β i) (hβ i) (hβB i) n hn x).trans (le_max_right _ _)
  have hds (i : ι) : SmoothPeriodicScalar (fun x => (d i x : ℂ)) := by
    let j₀ := opticalJacobian (a₀ i) (fun _ => 1)
    have hj := opticalJacobian_smooth (a₀ i) (fun _ => 1) (ha₀ i) contDiff_const
      (hpos i) (fun _ => zero_lt_one)
    have hjper := opticalJacobian_periodic (a₀ i) (fun _ => 1) (hper i) (fun _ => rfl)
    exact axialOpticalTransportedProfile_smooth (T i).ψ (T i).smooth_inverse (J i) (β i)
      (axialProfile_smooth j₀ hjper hj) (hβ i)
  have hCorr (i : ι) (u : Cell → ℝ) (hu : SmoothPeriodicScalar (fun x => (u x : ℂ)))
      (hUb : AxialDerivativesBounded 3 Dm u) :
      AxialDerivativesBounded 2 Um (axialDensityCorrection u (f i)) := by
    obtain ⟨hm,hfFloor,hfs,hfB⟩ := fixedAxialOptical_haarReference_halfDensity_uniform
      (hα i) ha (hFloor i) (hBudget i) (hpos i)
    have hb := axialDensityCorrection_axialDerivativesBounded_uniform 2 hm u (f i) hu hfs hfFloor hUb hfB
    exact fun n hn x => (hb n hn x).trans (le_max_right _ _)
  have hWb (i : ι) : AxialDerivativesBounded 2 Um (W i) := by
    have hκ := transverseHaarReference_opticalStrength_bounds (hα i) ha (hFloor i) (hBudget i)
    have hκ' : a ≤ κ i ∧ κ i ≤ B := hκ
    refine hCorr i (fun _ => κ i) contDiff_const (axialConstant_budget 3 ?_ ?_)
    · exact hB.le.trans (le_max_left _ _)
    · exact (abs_of_nonneg (ha.le.trans hκ'.1)).trans_le (hκ'.2.trans (le_max_left _ _))
  refine ⟨a^2/B,by positivity,Am,le_max_left _ _,Dm,hB.le.trans (le_max_left _ _),
    Um,le_max_left _ _,Um,le_max_left _ _,?_,hAb,hDb,?_,?_⟩
  · intro i
    exact fixedAxialOptical_haarReference_transportedProfile_floor
      (hα i) ha (hFloor i) (hBudget i) (hpos i)
  · intro i
    exact hCorr i (d i) (hds i) (fun n hn => hDb i n (hn.trans (by decide)))
  · intro i x
    exact hWb i 0 (by decide) x

end PeriodicAcoustic.Class42
