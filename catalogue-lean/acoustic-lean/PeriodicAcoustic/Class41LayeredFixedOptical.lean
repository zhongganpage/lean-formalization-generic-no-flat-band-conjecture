import PeriodicAcoustic.Class41LayeredFixedPotential

/-! The uniform small-error radius on the physical layered pencil, with
the finite shell clearance as its remaining input. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped Classical ContDiff

namespace PeriodicAcoustic.Class41

open Class31 Class35 Class37 Class38 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

set_option maxHeartbeats 3000000 in
/-- Transport the fixed optical clearance to the original layered
operator. A single radius and eventual set work for every smooth error
with that axial derivative budget. -/
theorem eventually_noFlatOn_layered_fixedOptical_of_shell_clearance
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
      NoFlatOn (stationaryField (v*axialProfile a₀+β i+p) G 0) (S i ∪ Iio 0) := by
  let hV : BoundedPotential (0 : Cell → ℝ) :=
    continuous_boundedPotential (continuous_const : Continuous (fun _ : Cell => (0 : ℝ)))
  have hOp : potentialOperator (0 : Cell → ℝ) hV = 0 := by
    ext1 u
    apply Lp.ext
    filter_upwards [potentialOperator_ae (0 : Cell → ℝ) hV u,
      Lp.coeFn_zero (α := Cell) (E := ℂ) (μ := (volume : Measure Cell)) (p := 2)] with x hx hzero
    rw [zero_apply, hzero]
    simpa only [Pi.zero_apply, Complex.ofReal_zero, zero_mul] using hx
  obtain ⟨ε,hε,hOmit⟩ :=
    eventually_omitsWithPotential_layered_fixedOptical_of_shell_clearance
      l S a₀ ha₀ hper hpos v hvt hv hvmin hvFloor β hβ ha hC hD₀ hFloor hBudget hFastBudget
      G hG hGsym hGpos hap₀ 0 hV (fun _ _ _ => rfl) hClear
  let ε₀ := min ε (a/2)
  refine ⟨ε₀,lt_min hε (by positivity),?_⟩
  filter_upwards [hOmit] with i hi
  intro p hp hpb E hE
  let α := v*axialProfile a₀+β i+p
  rcases hE with hE | hE
  · obtain ⟨k,hk⟩ := hi p hp (fun n hn x => (hpb n hn x).trans (min_le_left _ _)) E hE
    rw [hOp, presentWithPotential_zero] at hk
    exact ⟨k,hk⟩
  · have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
    have hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)) := by
      change ContDiff ℝ ∞ (fun x : Phase => (α (torusProjection x) : ℂ))
      simpa only [α, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul,
        Function.comp_apply] using (((hv.mul h₀).add (hβ i)).add hp)
    have hαpos (x : Cell) : 0 < α x := by
      have hpFloor := (abs_le.mp (hpb 0 (by decide) x)).1
      change -ε₀ ≤ p x at hpFloor
      have hFloorAt := hFloor i x
      have hεa : ε₀ ≤ a/2 := min_le_right _ _
      change 0 < (v*axialProfile a₀+β i) x+p x
      linarith only [hpFloor, hFloorAt, hεa, ha]
    have hc := stationaryField_continuous α G 0 (Complex.continuous_re.comp hαs.continuous) hG
    obtain ⟨b,hb,hell⟩ := (positiveField_iff_uniform hc).mp
      (stationaryField_positive α G 0 hαpos hGpos)
    exact ⟨0,fun h => (not_lt_of_ge (present_nonneg hb.le (continuous_boundedField hc) hell h)) hE⟩

end PeriodicAcoustic.Class41

