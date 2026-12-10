import PeriodicAcoustic.Class227RaisedAxialWindow
import PeriodicAcoustic.Class227OuterCoreSum

/-! The only remaining input to the Class 227 closed window is positivity
of the two literal finite matrices. -/

noncomputable section

open UnitAddTorus Set
open scoped ComplexOrder

namespace PeriodicAcoustic.Inertia.R159

theorem class227_exteriorBound_actual :
    Class227ExteriorBound (2+Real.sqrt 120/5-1/50) := by
  intro s hs u hz
  exact class227_exterior_exact_floor hs u hz

theorem noFlatOn_class227_of_finite_certificates (ε : ℝ) (hε : |ε| < 1)
    (hPlus : (class227CoreMatrix 1 (104/25)).PosDef)
    (hMinus : (class227CoreMatrix (-1) (104/25)).PosDef) :
    NoFlatOn (etaField ε) (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  apply noFlatOn_class227_of_finite_and_exterior ε hε _
    class227_exterior_turningWell_margin class227_exteriorBound_actual
  intro s hs
  rcases hs with h | h
  · simpa only [h] using hPlus
  · simpa only [h] using hMinus

theorem noFlatOn_class227_raisedAxial_of_finite_certificates (ε : ℝ) (hε : |ε| < 1)
    (B : Field) (hB : BoundedField B)
    (d : Cell → ℝ) (hd : BoundedPotential d) (hd0 : ∀ x, 0 ≤ d x)
    (hRep : ∀ x i j, B x i j = etaField ε x i j + (if i = 0 ∧ j = 0 then d x else 0))
    (hPlus : (class227CoreMatrix 1 (104/25)).PosDef)
    (hMinus : (class227CoreMatrix (-1) (104/25)).PosDef) :
    NoFlatOn B (Icc 0 ((104/25 : ℝ)*Real.pi^2)) := by
  apply noFlatOn_class227_raisedAxial_of_finite_and_exterior ε hε B hB d hd hd0 hRep _
    class227_exterior_turningWell_margin class227_exteriorBound_actual
  intro s hs
  rcases hs with h | h
  · simpa only [h] using hPlus
  · simpa only [h] using hMinus

theorem class227_core_diagonal_scaled_500 (r : Index) :
    500 * (class227CoreDiagonal r-41/10) =
      40*(r 0 : ℝ)^2 + 1000*angularCornerMin r - 2050 := by
  unfold class227CoreDiagonal
  ring

theorem class227_core_diagonal_scaled_1250 (r : Index) :
    1250 * (class227CoreDiagonal r-104/25) =
      100*(r 0 : ℝ)^2 + 2500*angularCornerMin r - 5200 := by
  unfold class227CoreDiagonal
  ring

end PeriodicAcoustic.Inertia.R159
