import PeriodicAcoustic.Class41LayeredFixedPotential
import PeriodicAcoustic.Class41LayeredWindingWindow
import PeriodicAcoustic.Class44DoubleOptical

/-! Original-coordinate Class 44 omission from the finite physical shell bound. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

theorem firstOpticalTransport_axialDerivativesBounded
    {J : ℝ → ℝ} (C : AxialOpticalChart J) {n : ℕ} {M : ℝ} {u : Cell → ℝ}
    (hu : AxialDerivativesBounded n M u) :
    AxialDerivativesBounded n M (firstOpticalTransport C u) := by
  intro k hk x
  rw [realCoordinateDeriv_iterate_firstOpticalTransport C u 0 (by decide) k]
  exact hu k hk _

theorem productTransverseMatrix_continuous
    (d B F : UnitAddCircle → ℝ) (hd : Continuous d) (hB : Continuous B) (hF : Continuous F)
    (i j : Fin 2) : Continuous (fun y => productTransverseMatrix d B F y i j) := by
  fin_cases i <;> fin_cases j
  · exact (hd.comp (continuous_apply 0)).mul (hB.comp (continuous_apply 1))
  · exact continuous_const
  · exact continuous_const
  · exact hF.comp (continuous_apply 1)

theorem productTransverseMatrix_positive
    (d B F : UnitAddCircle → ℝ)
    (hd : ∀ x, 0 < d x) (hB : ∀ z, 0 < B z) (hF : ∀ z, 0 < F z)
    (y : TransverseCell) (u : TransversePhase) (hu : u ≠ 0) :
    0 < ∑ i, ∑ j, productTransverseMatrix d B F y i j*(u i*u j) := by
  have hs : (∑ i, ∑ j, productTransverseMatrix d B F y i j*(u i*u j)) =
      (d (y 0)*B (y 1))*(u 0)^2 + F (y 1)*(u 1)^2 := by
    simp [Fin.sum_univ_two, productTransverseMatrix, pow_two]
  rw [hs]
  have hdb := mul_pos (hd (y 0)) (hB (y 1))
  have hf := hF (y 1)
  by_cases hzero : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro h
      apply hu
      funext i
      fin_cases i <;> assumption
    simp only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
    exact mul_pos hf (by rw [← sq_abs]; exact sq_pos_of_pos (abs_pos.mpr h₁))
  · exact add_pos_of_pos_of_nonneg (mul_pos hdb (by rw [← sq_abs]; exact sq_pos_of_pos (abs_pos.mpr hzero)))
      (mul_nonneg hf.le (sq_nonneg _))

/-- The physical inputs to the signed comparison, with the axial profile and
its correction expressed in the two fixed optical coordinates. -/
def ProductTransverseOpticalShellClearance
    {ι : Type*} (l : Filter ι) (d B F : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (ha₀pos : ∀ t, 0 < a₀ t) (β : ι → Cell → ℝ)
    {ap₀ : ℝ} (hap₀ : 0 < ap₀) : Prop :=
  let C := firstTransverseOpticalChart d hd hdpos
  let T := fixedAxialOpticalDisplacement a₀ ha₀ hper ha₀pos
  let J := axialProfile (opticalJacobian a₀ (fun _ => 1))
  let g (i : ι) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (β i))
  let U (i : ι) := axialDensityCorrection (g i) (axialOpticalHalfDensity T.ψ J)
  let G := firstOpticalLayeredMatrix d B F
  let hG := layeredTransverseMatrix_continuous (fun z => layeredOpticalStrength d * B z) 0 F
    ((continuous_of_smooth_circle hBs).const_mul _) continuous_const (continuous_of_smooth_circle hFs)
  let hGsym := layeredTransverseMatrix_symmetric (fun z => layeredOpticalStrength d * B z) 0 F
  ∀ (cg : ∀ i, Continuous (g i)) (cU : ∀ i, Continuous (U i))
    (cutoff : ℕ) {τ : ℝ}, 0 < τ →
    ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
    ∀ᶠ i in l, ∀ E ∈ Ici (0 : ℝ), ∃ (b : TransversePhase) (ap : ℝ)
      (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
      let χ := finitePaddedShellProjection rows
        (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
      let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
        (axialProfileMultiplier (g i) (cg i)) (axialProfileMultiplier (U i) (cU i))
      ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ

set_option maxHeartbeats 4000000 in
/-- The signed layered comparison, with its stationary optical potential, gives
all-energy omission in the original coordinates and a common axial error radius. -/
theorem eventually_noFlatOn_productTransverse_of_shell_clearance
    {ι : Type*} (l : Filter ι) (d B F a₁ : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun x : ℝ => a₁ (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (ha₁pos : ∀ x, 0 < a₁ x)
    (a₀ : ℝ → ℝ) (ha₀ : ContDiff ℝ ∞ a₀) (hper : Function.Periodic a₀ 1)
    (ha₀pos : ∀ t, 0 < a₀ t)
    (β : ι → Cell → ℝ) (hβ : ∀ i, SmoothPeriodicScalar (fun x => (β i x : ℂ)))
    {a A D : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hFloor : ∀ i x, a ≤ ((fun y : Cell => a₁ (y 2))*axialProfile a₀+β i) x)
    (hBudget : ∀ i, AxialDerivativesBounded 4 A ((fun y : Cell => a₁ (y 2))*axialProfile a₀+β i))
    (hFastBudget : ∀ i, AxialDerivativesBounded 4 D (β i))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hClear : ProductTransverseOpticalShellClearance l d B F hd hBs hFs hdpos
      a₀ ha₀ hper ha₀pos β hap₀) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (stationaryField ((fun y : Cell => a₁ (y 2))*axialProfile a₀+β i+p)
        (productTransverseMatrix d B F) 0) univ := by
  let C := firstTransverseOpticalChart d hd hdpos
  let v (x : Cell) := a₁ (x 2)
  let G := firstOpticalLayeredMatrix d B F
  let B' (z : UnitAddCircle) := layeredOpticalStrength d * B z
  let hB := continuous_of_smooth_circle hBs
  let hF := continuous_of_smooth_circle hFs
  let hG := layeredTransverseMatrix_continuous B' 0 F (hB.const_mul _) continuous_const hF
  let hGsym := layeredTransverseMatrix_symmetric B' 0 F
  have hc : 0 < layeredOpticalStrength d := by
    exact one_div_pos.mpr (sq_pos_of_pos
      (opticalLength_pos (fun t : ℝ => d (t : UnitAddCircle)) (fun _ => 1)
        hd.continuous continuous_const (fun x => hdpos x) (fun _ => zero_lt_one)))
  have hGpos := layeredTransverseMatrix_positive B' 0 F hFpos (fun z => by
    simpa [layeredPerpendicularConductivity, B'] using mul_pos hc (hBpos z))
  obtain ⟨vmin,hvmin,hvFloor,_⟩ :=
    exists_layeredTransverse_common_floor a₁ a₁ ha₁ ha₁ ha₁pos ha₁pos
  have hvT : TransverseFunction v := fun x y hxy => congrArg a₁ (hxy 2 (by decide))
  have hvS : SmoothPeriodicScalar (fun x => (v x : ℂ)) := layeredOpticalLastScalar_smooth a₁ ha₁
  let β' (i : ι) := firstOpticalTransport C (β i)
  have hβ' (i : ι) := firstOpticalTransport_smooth C (hβ i)
  have hTransport (i : ι) : firstOpticalTransport C (v*axialProfile a₀+β i) =
      v*axialProfile a₀+β' i := firstOpticalTransport_separated C a₀ hper a₁ (β i)
  have hFloor' (i : ι) (x : Cell) : a ≤ (v*axialProfile a₀+β' i) x := by
    rw [← hTransport i]
    exact hFloor i _
  have hBudget' (i : ι) : AxialDerivativesBounded 4 A (v*axialProfile a₀+β' i) :=
    hTransport i ▸ firstOpticalTransport_axialDerivativesBounded C (hBudget i)
  obtain ⟨Vx,hVxc,hV,_hComm,hFibre⟩ :=
    exists_firstOptical_present_iff_layeredPotential d B F hd hdpos hBs hF
  let V (x : Cell) := B (x 2)*Vx (x 1)
  have hVt : TransverseFunction V := by
    intro x y h
    simp only [V, h 1 (by decide), h 2 (by decide)]
  obtain ⟨ε,hε,hOmit⟩ :=
    eventually_omitsWithPotential_layered_fixedOptical_of_shell_clearance l (fun _ => Ici 0)
      a₀ ha₀ hper ha₀pos v hvT hvS hvmin (fun x => hvFloor (x 2))
      β' hβ' ha hA hD hFloor' hBudget'
      (fun i => firstOpticalTransport_axialDerivativesBounded C (hFastBudget i))
      G hG hGsym hGpos hap₀ V hV hVt hClear
  let ε₀ := min ε (a/2)
  have hε₀ : 0 < ε₀ := lt_min hε (by positivity)
  refine ⟨ε₀,hε₀,?_⟩
  filter_upwards [hOmit] with i hi
  intro p hp hpb E _
  let α := v*axialProfile a₀+β i+p
  have hps := firstOpticalTransport_smooth C hp
  have hpb' : AxialDerivativesBounded 4 ε (firstOpticalTransport C p) :=
    firstOpticalTransport_axialDerivativesBounded C (fun k hk x =>
      (hpb k hk x).trans (min_le_left _ _))
  have hc₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀ hper ha₀)
  have hαs : SmoothPeriodicScalar (fun x => (α x : ℂ)) := by
    change ContDiff ℝ ∞ (fun x : Phase => (α (torusProjection x) : ℂ))
    simpa only [α, Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul,
      Function.comp_apply] using (((hvS.mul hc₀).add (hβ i)).add hp)
  have hαc : Continuous α := Complex.continuous_re.comp hαs.continuous
  rcases le_or_gt 0 E with hE | hE
  · obtain ⟨k,hk⟩ := hi (firstOpticalTransport C p) hps hpb' E hE
    have hα' : firstOpticalTransport C α =
        v*axialProfile a₀+β' i+firstOpticalTransport C p := by
      calc
        _ = firstOpticalTransport C (v*axialProfile a₀+β i) + firstOpticalTransport C p := rfl
        _ = _ := congrArg (fun Z => Z + firstOpticalTransport C p) (hTransport i)
    exact ⟨k,fun h => hk (hα' ▸ (hFibre α hαc k E).mp h)⟩
  · have hOrig := stationaryField_continuous α (productTransverseMatrix d B F) 0 hαc
      (productTransverseMatrix_continuous d B F (continuous_of_smooth_circle hd) hB hF)
    have hαpos (x : Cell) : 0 < α x := by
      have hpFloor := (abs_le.mp (hpb 0 (by decide) x)).1
      change -ε₀ ≤ p x at hpFloor
      have hFloorAt := hFloor i x
      have hεa : ε₀ ≤ a/2 := min_le_right _ _
      change 0 < (v*axialProfile a₀+β i) x+p x
      linarith only [hpFloor, hFloorAt, hεa, ha]
    have hPos := stationaryField_positive α (productTransverseMatrix d B F) 0 hαpos
      (productTransverseMatrix_positive d B F hdpos hBpos hFpos)
    obtain ⟨c,hc,hell⟩ := (positiveField_iff_uniform hOrig).mp hPos
    exact ⟨0,fun h => (not_lt_of_ge (present_nonneg hc.le (continuous_boundedField hOrig) hell h)) hE⟩

end PeriodicAcoustic.Class44
