import PeriodicAcoustic.Class43AxialSector
import PeriodicAcoustic.PotentialFibre

/-! The axial and potential multipliers act on the same physical values. -/

noncomputable section

open MeasureTheory UnitAddTorus

namespace PeriodicAcoustic.Class39

open Class43

attribute [local instance] circleHaarMeasureSpace

/-- Ordinary potential multiplication agrees with the multiplier used
in the axial-profile identities. -/
theorem potentialOperator_eq_axialProfileMultiplier (V : Cell → ℝ) (hV : BoundedPotential V)
    (hcont : Continuous V) :
    potentialOperator V hV = axialProfileMultiplier V hcont := rfl

/-- Splitting a continuous optical scalar correction splits its
physical multiplication operator. -/
theorem axialProfileMultiplier_add (W U : Cell → ℝ) (hW : Continuous W) (hU : Continuous U)
    (hSum : Continuous (fun x => W x + U x)) :
    axialProfileMultiplier (fun x => W x + U x) hSum =
      axialProfileMultiplier W hW + axialProfileMultiplier U hU := by
  ext1 f
  apply Lp.ext
  simp only [add_apply]
  filter_upwards
    [fieldEntryCLM_ae (fun x _ _ => W x + U x) (continuous_boundedField (fun _ _ => hSum)) 0 0 f,
      fieldEntryCLM_ae (fun x _ _ => W x) (continuous_boundedField (fun _ _ => hW)) 0 0 f,
      fieldEntryCLM_ae (fun x _ _ => U x) (continuous_boundedField (fun _ _ => hU)) 0 0 f,
      Lp.coeFn_add (axialProfileMultiplier W hW f) (axialProfileMultiplier U hU f)]
    with x hWU hWx hUx hadd
  change axialProfileMultiplier (fun y => W y + U y) hSum f x =
    ((W x + U x : ℝ) : ℂ) * f x at hWU
  change axialProfileMultiplier W hW f x = (W x : ℂ) * f x at hWx
  change axialProfileMultiplier U hU f x = (U x : ℂ) * f x at hUx
  rw [hWU,hadd,Pi.add_apply,hWx,hUx,Complex.ofReal_add,add_mul]

end PeriodicAcoustic.Class39
