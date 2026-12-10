import PeriodicAcoustic.Class43StationaryBottom
import PeriodicAcoustic.ShearAdjustment

/-! Exact closed slopes in Class 43 and the corresponding periodic shear. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class43

/-- The literal stationary transverse tensor with slope `c + ∇ψ`, where `ψ`
depends only on the transverse coordinates. -/
def closedSlopeField (α : Cell → ℝ) (G : TransverseCell → Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (ψ : Cell → ℝ) : Field :=
  fun x => stationaryField α G (fun j => c j + realCoordinateDeriv j.succ ψ x) x

/-- Axial profile in the constant-slope coordinates. -/
def transportedAxialProfile (α ψ : Cell → ℝ) : Cell → ℝ :=
  α ∘ displacementMap (shearDisplacement ψ)

/-- The Jacobian adds the transverse derivative of the shear to the
constant slope and the inverse translation restores the original profile. -/
theorem shearPullbackField_stationary (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) :
    shearPullbackField ψ (stationaryField (transportedAxialProfile α ψ) G c) =
      closedSlopeField α G c ψ := by
  have htrans : TransverseFunction transversePoint := by
    intro x y h
    funext j
    exact h j.succ (Fin.succ_ne_zero j)
  have ht (x : Cell) := transverse_shear_eq htrans (-ψ) x
  have ha (x : Cell) : transportedAxialProfile α ψ
      (displacementMap (shearDisplacement (-ψ)) x) = α x := by
    exact congrArg α (shearMap_leftInverse hp x)
  have h1 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 1 = f 0 := rfl
  have h2 (a : ℝ) (f : Fin 2 → ℝ) : Fin.cases a f 2 = f 1 := rfl
  funext x i j
  rw [shearPullbackField_entry, shearMatrix hp]
  simp only [closedSlopeField, stationaryField, ht, ha]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Fin.sum_univ_two, horizontalLift, shearFrame, h1, h2] <;> ring

/-- The weak fibre at the same real phase and energy is carried exactly to
the constant-slope stationary tensor by the periodic shear. -/
theorem closedSlopeField_present_iff (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (k : Phase) (E : ℝ) :
    Present (closedSlopeField α G c ψ) k E ↔
      Present (stationaryField (transportedAxialProfile α ψ) G c) k E := by
  rw [← shearPullbackField_stationary α G c hp]
  exact shearPullbackField_present_iff hp hψ _ k E

/-- Every verified no-flat window for the transported profile applies in the
original closed-slope geometry. -/
theorem closedSlopeField_noFlatOn_iff (α : Cell → ℝ)
    (G : TransverseCell → Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ)
    {ψ : Cell → ℝ} (hp : TransverseFunction ψ) (hψ : ContDiff ℝ ∞ (ψ ∘ torusProjection))
    (I : Set ℝ) :
    NoFlatOn (closedSlopeField α G c ψ) I ↔
      NoFlatOn (stationaryField (transportedAxialProfile α ψ) G c) I := by
  simp only [NoFlatOn, closedSlopeField_present_iff α G c hp hψ]

end PeriodicAcoustic.Class43
