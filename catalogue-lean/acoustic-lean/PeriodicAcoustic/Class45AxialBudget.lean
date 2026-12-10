import PeriodicAcoustic.Class45WindingCharacters
import PeriodicAcoustic.Class43FastAxialBounds

/-! Axial differentiation leaves both fast torus points fixed. The
same bounds hold for independent rates and every compensating integer. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff

namespace PeriodicAcoustic.Class45

open Class39 Class43

theorem realCoordinateDeriv_compensatedWinding (f : TransverseFastCell → ℝ)
    (N M : ℕ) (k : ℤ) :
    realCoordinateDeriv 0 (fun x => f (compensatedFastPoint N M k x)) =
      fun x => transverseFastAxialDerivative f (compensatedFastPoint N M k x) := by
  funext x
  let u : TransverseCell := ![N • x 1+k • x 2,M • x 2]
  have h (t : ℝ) : compensatedFastPoint N M k (x+coordinateShift 0 t) =
      transverseFastPoint (x+coordinateShift 0 t) u := by
    have h1 : (x+coordinateShift 0 t) 1 = x 1 := by simp [coordinateShift]
    have h2 : (x+coordinateShift 0 t) 2 = x 2 := by simp [coordinateShift]
    simp only [compensatedFastPoint,h1,h2,u]
  have hh := congrFun (realCoordinateDeriv_transverseFastSlice f u) x
  change deriv (fun t : ℝ => f (transverseFastPoint (x+coordinateShift 0 t) u)) 0 = _ at hh
  change deriv (fun t : ℝ => f (compensatedFastPoint N M k (x+coordinateShift 0 t))) 0 = _
  simp_rw [h]
  exact hh

theorem realCoordinateDeriv_iterate_compensatedWinding (f : TransverseFastCell → ℝ)
    (N M j : ℕ) (k : ℤ) :
    (realCoordinateDeriv 0)^[j] (fun x => f (compensatedFastPoint N M k x)) =
      fun x => (transverseFastAxialDerivative^[j] f) (compensatedFastPoint N M k x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,realCoordinateDeriv_compensatedWinding]
    simp only [Function.iterate_succ_apply']

/-- One bound works for all axial derivatives through the chosen order,
independently of both fast frequencies and of the transverse compensation. -/
theorem exists_compensatedWindingAxialDerivativesBounded
    {f : TransverseFastCell → ℝ} (hf : ContDiff ℝ ∞ (f ∘ transverseFastProjection))
    (j : ℕ) :
    ∃ B ≥ 0, ∀ (N M : ℕ) (k : ℤ),
      AxialDerivativesBounded j B (fun x => f (compensatedFastPoint N M k x)) := by
  obtain ⟨B,hB,h,_⟩ := exists_transverseFastAxialDerivativesBounded hf j
  refine ⟨B,hB,fun N M k l hl x => ?_⟩
  rw [realCoordinateDeriv_iterate_compensatedWinding]
  exact h l hl _

end PeriodicAcoustic.Class45

