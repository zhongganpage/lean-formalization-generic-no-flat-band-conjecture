import PeriodicAcoustic.Class45IndexedLayeredPerturbation
import PeriodicAcoustic.Class41LayeredPerturbation
import PeriodicAcoustic.Class39ConstantTransverseSmallError

/-! A single eventual set for all small normalized axial errors. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped Classical ContDiff

namespace PeriodicAcoustic.Class45

open Class31 Class35 Class37 Class38 Class39 Class41 Class43

set_option maxHeartbeats 2400000 in
/-- The normalized family has one omission radius and one eventual set of
indices for all small axial coefficient and potential perturbations. -/
theorem eventually_omitsWithPotential_indexedLayered_of_shell_clearance
    {ι : Type*} (l : Filter ι) (S : ι → Set ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (hG : ∀ i j, Continuous fun y => G y i j)
    (hGsym : ∀ y i j, G y i j = G y j i)
    (hGpos : ∀ y (z : TransversePhase), z ≠ 0 → 0 < ∑ i, ∑ j, G y i j*(z i*z j))
    {ap₀ : ℝ} (hap₀ : 0 < ap₀)
    (αref : ι → Cell → ℝ) (hαrefs : ∀ j, SmoothPeriodicScalar (fun x => (αref j x : ℂ)))
    (hTrans : ∀ j, TransverseFunction (αref j))
    {a a₀ A Aref D U₀ : ℝ} (ha : 0 < a) (ha₀ : 0 < a₀)
    (hA : 0 ≤ A) (hAref : 0 ≤ Aref) (hD : 0 ≤ D) (hU₀ : 0 ≤ U₀)
    (hFloorRef : ∀ j x, a₀ ≤ αref j x)
    (hRefBudget : ∀ j, AxialDerivativesBounded 1 Aref (αref j))
    (d U : ι → Cell → ℝ)
    (hds : ∀ j, SmoothPeriodicScalar (fun x => (d j x : ℂ)))
    (hUs : ∀ j, SmoothPeriodicScalar (fun x => (U j x : ℂ)))
    (hd : ∀ j, AxialDerivativesBounded 4 D (d j))
    (hU : ∀ j, AxialDerivativesBounded 2 U₀ (U j))
    (hFloor : ∀ j x, a ≤ (αref j+d j) x)
    (hBudget : ∀ j, AxialDerivativesBounded 4 A (αref j+d j))
    (W₀ : ι → CellL2 →L[ℂ] CellL2) (hW₀ : ∀ j, IsSelfAdjoint (W₀ j))
    {Wmax : ℝ} (hWmax : 0 ≤ Wmax) (hW₀Cap : ∀ j, ‖W₀ j‖ ≤ Wmax)
    (V : CellL2 →L[ℂ] CellL2) (hV : IsSelfAdjoint V)
    (hVrow : ∀ m f, axialL2Projection m (V f) = V (axialL2Projection m f))
    (hClear : ∀ (cutoff : ℕ) {τ : ℝ}, 0 < τ →
      ∀ (rows : Finset ℤ) {L δ : ℝ}, 0 < L → 0 < δ →
      ∀ᶠ j in l, ∀ E ∈ S j, ∃ (b : TransversePhase) (ap : ℝ)
        (hell : RealElliptic (stationaryField (fun _ => ap) G 0) ap₀),
        let χ := finitePaddedShellProjection rows
          (fun r => (paddedTransverseRowShell G hG hGsym ap hap₀ hell b 0 E L r).starProjection)
        let K := class39OmittedBlocks ((Real.pi:ℂ)+(τ:ℂ)*Complex.I)
          (axialProfileMultiplier (d j) (Complex.continuous_re.comp (hds j).continuous))
          (axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous))
        ‖χ.comp ((finiteOmittedAxialMatrix cutoff rows K).comp χ)‖ ≤ δ) :
    ∃ ε > 0, ∀ᶠ j in l, ∀ (e w : Cell → ℝ)
      (_hes : SmoothPeriodicScalar (fun x => (e x : ℂ)))
      (hws : SmoothPeriodicScalar (fun x => (w x : ℂ))),
      AxialDerivativesBounded 4 ε e → AxialDerivativesBounded 2 ε w →
      let Uop := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
      let wop := axialProfileMultiplier w (Complex.continuous_re.comp hws.continuous)
      ∀ E ∈ S j, ∃ k : Phase,
        ¬ PresentWithPotential (stationaryField (αref j+(d j+e)) G 0)
          ((W₀ j+(Uop+wop))+V) k E := by
  have hBaseS (j : ι) : SmoothPeriodicScalar (fun x => ((αref j+d j) x : ℂ)) := by
    simp only [Pi.add_apply,Complex.ofReal_add]
    exact (hαrefs j).add (hds j)
  obtain ⟨η,hη,hOmit⟩ := exists_indexedLayeredOptical_perturbation_radius l S G hG hGsym hGpos
    hap₀ αref hαrefs hTrans (show 0 < a/2 by positivity) ha₀ (show 0 ≤ A+1 by positivity)
    hAref hD hU₀ hFloorRef hRefBudget d U hds hUs hd hU W₀ hW₀ hWmax hW₀Cap V hV hVrow hClear
  let ε := min η (min 1 (a/2))
  have hε : 0 < ε := lt_min hη (lt_min zero_lt_one (by positivity))
  have hεη : ε ≤ η := min_le_left _ _
  have hε₁ : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  let Admissible := {p : (Cell → ℝ) × (Cell → ℝ) //
    SmoothPeriodicScalar (fun x => (p.1 x : ℂ)) ∧ AxialDerivativesBounded 4 ε p.1 ∧
      SmoothPeriodicScalar (fun x => (p.2 x : ℂ)) ∧ AxialDerivativesBounded 2 ε p.2}
  have hZeroSmooth : SmoothPeriodicScalar (fun x => ((0 : Cell → ℝ) x : ℂ)) := by
    simpa only [Pi.zero_apply,Complex.ofReal_zero] using
      (show SmoothPeriodicScalar (fun _ : Cell => (0:ℂ)) from contDiff_const)
  have hZeroDeriv : realCoordinateDeriv 0 (0 : Cell → ℝ) = 0 := funext (fun _ => deriv_const _ _)
  have hZeroBound (n : ℕ) : AxialDerivativesBounded n ε (0 : Cell → ℝ) := by
    intro k _ x
    rw [(Function.IsFixedPt.iterate hZeroDeriv k).eq,Pi.zero_apply,abs_zero]
    exact hε.le
  let initial : Admissible :=
    ⟨(0,0),hZeroSmooth,hZeroBound 4,hZeroSmooth,hZeroBound 2⟩
  let P (j : ι) (p : Admissible) :=
    let Uop := axialProfileMultiplier (U j) (Complex.continuous_re.comp (hUs j).continuous)
    let wop := axialProfileMultiplier p.val.2 (Complex.continuous_re.comp p.property.2.2.1.continuous)
    ∀ E ∈ S j, ∃ k : Phase,
      ¬ PresentWithPotential (stationaryField (αref j+(d j+p.val.1)) G 0)
        ((W₀ j+(Uop+wop))+V) k E
  refine (eventually_forall_of_eventually_all_selections l (fun _ => initial) P ?_).mono ?_
  swap
  · intro j hj e w hes hws he hw
    exact hj ⟨(e,w),hes,he,hws,hw⟩
  intro c
  let e (j : ι) := (c j).val.1
  let w (j : ι) := (c j).val.2
  let α (j : ι) := αref j+(d j+e j)
  have heSmooth (j : ι) := (c j).property.1
  have hwSmooth (j : ι) := (c j).property.2.2.1
  have hEq (j : ι) : α j = (αref j+d j)+e j := (add_assoc (αref j) (d j) (e j)).symm
  have hαSmooth (j : ι) : SmoothPeriodicScalar (fun x => (α j x : ℂ)) := by
    rw [hEq]
    change ContDiff ℝ ∞ (fun x : Phase => (((αref j+d j+e j) (torusProjection x)) : ℂ))
    simpa only [Pi.add_apply,Complex.ofReal_add,Function.comp_apply] using
      (hBaseS j).add (heSmooth j)
  have hαFloor (j : ι) (x : Cell) : a/2 ≤ α j x := by
    have he : -ε ≤ e j x := (abs_le.mp ((c j).property.2.1 0 (by decide) x)).1
    rw [hEq,Pi.add_apply]
    linarith only [hFloor j x,he,hεa]
  have hαBudget (j : ι) : AxialDerivativesBounded 4 (A+1) (α j) := by
    rw [hEq]
    intro n hn x
    exact (((hBudget j).add (c j).property.2.1 (hBaseS j) (heSmooth j)) n hn x).trans
      (add_le_add_right hε₁ A)
  exact hOmit α e w hαSmooth heSmooth hwSmooth (fun _ _ => rfl) hαFloor hαBudget
    (fun j n hn x => ((c j).property.2.1 n hn x).trans hεη)
    (fun j n hn x => ((c j).property.2.2.2 n hn x).trans hεη)

end PeriodicAcoustic.Class45
