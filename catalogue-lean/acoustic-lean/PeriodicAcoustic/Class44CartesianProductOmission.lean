import PeriodicAcoustic.Class44ProductOmission
import PeriodicAcoustic.Class44DoubleOpticalWinding

/-! The Cartesian winding specialization, including positivity only for
sufficiently large winding degrees. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class44

open Class35 Class37 Class38 Class39 Class41 Class43

attribute [local instance] circleHaarMeasureSpace

/-- Literal original-coordinate winding and a slow axial perturbation. -/
def productTransverseWindingField
    (d B F a₀ a₁ : UnitAddCircle → ℝ) (β : UnitAddTorus (Fin 4) → ℝ) (N : ℕ)
    (p : Cell → ℝ) : Field :=
  stationaryField (fun x => a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))+p x)
    (productTransverseMatrix d B F) 0

private theorem axialProfile_circleLift (a₀ : UnitAddCircle → ℝ)
    (hper : Function.Periodic (fun t : ℝ => a₀ (t : UnitAddCircle)) 1) (x : Cell) :
    axialProfile (fun t : ℝ => a₀ (t : UnitAddCircle)) x = a₀ (x 0) := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  exact axialProfile_lift _ hper y

set_option maxHeartbeats 3500000 in
/-- The shell bound for the literal winding yields all-energy omission
with a single perturbation radius and a single lower winding threshold. -/
theorem eventually_class44_cartesian_noFlatOn_of_shell_clearance
    (d B F a₀ a₁ : UnitAddCircle → ℝ)
    (hd : ContDiff ℝ ∞ (fun x : ℝ => d (x : UnitAddCircle)))
    (hBs : ContDiff ℝ ∞ (fun x : ℝ => B (x : UnitAddCircle)))
    (hFs : ContDiff ℝ ∞ (fun x : ℝ => F (x : UnitAddCircle)))
    (ha₀ : ContDiff ℝ ∞ (fun x : ℝ => a₀ (x : UnitAddCircle)))
    (ha₁ : ContDiff ℝ ∞ (fun x : ℝ => a₁ (x : UnitAddCircle)))
    (hdpos : ∀ x, 0 < d x) (hBpos : ∀ x, 0 < B x) (hFpos : ∀ x, 0 < F x)
    (ha₀pos : ∀ x, 0 < a₀ x) (ha₁pos : ∀ x, 0 < a₁ x)
    (β : UnitAddTorus (Fin 4) → ℝ) (hβ : ContDiff ℝ ∞ (β ∘ fastTorusProjection))
    (hMean : ∀ x : Cell, (∫ u : UnitAddCircle, β (fastCirclePoint x u)) = 0)
    {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᶠ N : ℕ in atTop, ∀ x : Cell,
      a ≤ a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1)))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (hClear :
      let a₀R (t : ℝ) := a₀ (t : UnitAddCircle)
      let hper : Function.Periodic a₀R 1 := fun x => by
        change a₀ ((x+1 : ℝ) : UnitAddCircle) = a₀ (x : UnitAddCircle)
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      ProductTransverseOpticalShellClearance (atTop : Filter ℕ) d B F hd hBs hFs hdpos
        a₀R ha₀ hper (fun t => ha₀pos t) (fun N x => β (fastCirclePoint x (N • x 1))) hap₀) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ p : Cell → ℝ,
      SmoothPeriodicScalar (fun x => (p x : ℂ)) → AxialDerivativesBounded 4 ε p →
      NoFlatOn (productTransverseWindingField d B F a₀ a₁ β N p) univ := by
  obtain ⟨Nbase,hBase⟩ := eventually_atTop.mp hFloor
  let idx (N : ℕ) := max N Nbase
  let βN (N : ℕ) (x : Cell) := β (fastCirclePoint x (N • x 1))
  let β' (N : ℕ) := βN (idx N)
  let a₀R (t : ℝ) := a₀ (t : UnitAddCircle)
  have hper : Function.Periodic a₀R 1 := fun x => by
    change a₀ ((x+1 : ℝ) : UnitAddCircle) = a₀ (x : UnitAddCircle)
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  let v (x : Cell) := a₁ (x 2)
  have hAxial (x : Cell) : axialProfile a₀R x = a₀ (x 0) := axialProfile_circleLift a₀ hper x
  have hv : SmoothPeriodicScalar (fun x => (v x : ℂ)) := layeredOpticalLastScalar_smooth a₁ ha₁
  have hβ' (N : ℕ) := fastWinding_smooth hβ (idx N)
  obtain ⟨D,hD,_,hFast⟩ := exists_fastAxialDerivativesBounded hβ 4
  have hRef : SmoothPeriodicScalar (fun x => ((v*axialProfile a₀R) x : ℂ)) := by
    have h₀ : SmoothPeriodicScalar (fun x => (axialProfile a₀R x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (axialProfile_smooth a₀R hper ha₀)
    change ContDiff ℝ ∞ (fun y : Phase => ((v*axialProfile a₀R) (torusProjection y) : ℂ))
    simpa only [Pi.mul_apply,Complex.ofReal_mul,Function.comp_apply] using hv.mul h₀
  obtain ⟨A,hA,hRefBudget⟩ := exists_axialDerivativesBounded_of_smooth hRef 4
  have hTot (N : ℕ) : AxialDerivativesBounded 4 (A+D) (v*axialProfile a₀R+β' N) :=
    hRefBudget.add (hFast (idx N)) hRef (hβ' N)
  have hFloor' (N : ℕ) (x : Cell) : a ≤ (v*axialProfile a₀R+β' N) x := by
    simpa only [Pi.add_apply, Pi.mul_apply, hAxial, v, β', βN,
      mul_comm (a₀ (x 0))] using hBase (idx N) (le_max_right _ _) x
  let C := firstTransverseOpticalChart d hd hdpos
  let T := fixedAxialOpticalDisplacement a₀R ha₀ hper (fun t => ha₀pos t)
  let J := axialProfile (opticalJacobian a₀R (fun _ => 1))
  let g (N : ℕ) := axialOpticalTransportedProfile T.ψ J (firstOpticalTransport C (βN N))
  let U (N : ℕ) := axialDensityCorrection (g N) (axialOpticalHalfDensity T.ψ J)
  obtain ⟨βA,βU,hβA,hβU,_,_,hProfile⟩ :=
    exists_doubleOpticalWinding_fastProfiles C a₀R ha₀ hper (fun t => ha₀pos t) β hβ hMean
  have cg (N : ℕ) : Continuous (g N) := by
    have hEq : firstOpticalTransport C (fun x : Cell => βA (fastCirclePoint x (N • x 1))) = g N :=
      (hProfile N).1
    rw [← hEq]
    exact Complex.continuous_re.comp (firstOpticalTransport_smooth C (fastWinding_smooth hβA N)).continuous
  have cU (N : ℕ) : Continuous (U N) := by
    have hEq : firstOpticalTransport C (fun x : Cell => βU (fastCirclePoint x (N • x 1))) = U N :=
      (hProfile N).2
    rw [← hEq]
    exact Complex.continuous_re.comp (firstOpticalTransport_smooth C (fastWinding_smooth hβU N)).continuous
  have hClear' : ProductTransverseOpticalShellClearance atTop d B F hd hBs hFs hdpos
        a₀R ha₀ hper (fun t => ha₀pos t) β' hap₀ := by
    intro cg' cU' cutoff τ hτ rows L δ hL hδ
    have h := hClear cg cU cutoff hτ rows hL hδ
    filter_upwards [eventually_ge_atTop Nbase,h] with N hN hN'
    have he : idx N = N := max_eq_left hN
    intro E hE
    obtain ⟨b,ap,hell,hSmall⟩ := hN' E hE
    refine ⟨b,ap,hell,?_⟩
    have hOp {u u' : Cell → ℝ} (hEq : u = u') (cu : Continuous u) (cu' : Continuous u') :
        axialProfileMultiplier u cu = axialProfileMultiplier u' cu' := by
      subst u'
      rfl
    dsimp only
    erw [hOp (congrArg g he) (cg' N) (cg N), hOp (congrArg U he) (cU' N) (cU N)]
    exact hSmall
  obtain ⟨ε,hε,hOmit⟩ := eventually_noFlatOn_productTransverse_of_shell_clearance atTop
    d B F a₁ hd hBs hFs ha₁ hdpos hBpos hFpos ha₁pos a₀R ha₀ hper (fun t => ha₀pos t)
    β' hβ' ha (add_nonneg hA hD) hD hFloor' hTot (fun N => hFast (idx N)) hap₀ hClear'
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop Nbase,hOmit] with N hN hN'
  have he : idx N = N := max_eq_left hN
  intro p hp hpb
  have hα :
      v*axialProfile a₀R+β' N+p =
        (fun x : Cell => a₀ (x 0)*a₁ (x 2)+β (fastCirclePoint x (N • x 1))+p x) := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, v, β', he, βN, hAxial,
      mul_comm (a₁ (x 2))]
  have h := hN' p hp hpb
  change NoFlatOn (stationaryField (v*axialProfile a₀R+β' N+p) (productTransverseMatrix d B F) 0) univ at h
  rw [hα] at h
  exact h

end PeriodicAcoustic.Class44
