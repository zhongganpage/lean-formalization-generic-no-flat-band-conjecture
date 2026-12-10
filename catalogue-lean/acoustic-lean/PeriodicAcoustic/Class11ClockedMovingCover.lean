import PeriodicAcoustic.Class11MarkingFromReturn
import PeriodicAcoustic.Class11NonlinearCover

/-! The normalized finite-return hypothesis supplies the marked lift
used by the physical moving-frame reduction. -/

noncomputable section

open Set UnitAddTorus
open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class11

/-- The finite return of a moving transverse chart certifies flat-energy
equivalence directly. In normalized moving coordinates the time
coordinate is m times the unit-cell time coordinate. -/
theorem flat_iff_of_clocked_moving_return (m : ℕ) (hm : 0 < m)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hClock : ∀ x, F x 0 = (m : ℝ)*x 0)
    (hAngular : ∀ j : Fin 3, j ≠ 0 → ∀ x, F (coordinateUnit j+x) = coordinateUnit j+F x)
    (hReturn : ∀ x, torusProjection (F (coordinateUnit 0+x)) = torusProjection (F x))
    (hVolume : ∀ x, |((fderiv ℝ F x).toLinearMap.toMatrix').det| = (m : ℝ))
    (A B : Field) (hA : ∀ i j, Continuous fun x => A x i j) (hB : BoundedField B)
    (a : ℝ) (ha : 0 < a) (hAell : RealElliptic A a)
    (hTransform : ∀ x, let D := (fderiv ℝ F x).toLinearMap.toMatrix'
      Matrix.of (A (torusProjection (F x))) = D * Matrix.of (B (torusProjection x)) * Dᵀ)
    (E : ℝ) : Flat A E ↔ Flat B E := by
  obtain ⟨N,hdet,hPeriod⟩ := exists_clockedCoverMarking m F hF.continuous hClock hAngular hReturn
  have hd : (realCoverMarking N).det = (m : ℝ) := hdet
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hM : (realCoverMarking N).det ≠ 0 := by rw [hd]; exact hmR.ne'
  have hJac (x : Phase) : |((fderiv ℝ F x).toLinearMap.toMatrix').det| = |(realCoverMarking N).det| := by
    rw [hVolume, hd, abs_of_pos hmR]
  exact flat_iff_of_nonlinear_moving_cover N hM F G hF hG hl hr hPeriod hJac
    A B hA hB a ha hAell hTransform E

/-- Reflection of a finite-return nonlinear moving frame excludes
flat bands on the laboratory period cell, using Class 03 for the
reflected coefficient on the enlarged cell. -/
theorem noFlatOn_of_clocked_moving_return_reflection (m : ℕ) (hm : 0 < m)
    (F G : Phase → Phase) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hl : Function.LeftInverse G F) (hr : Function.RightInverse G F)
    (hClock : ∀ x, F x 0 = (m : ℝ)*x 0)
    (hAngular : ∀ j : Fin 3, j ≠ 0 → ∀ x, F (coordinateUnit j+x) = coordinateUnit j+F x)
    (hReturn : ∀ x, torusProjection (F (coordinateUnit 0+x)) = torusProjection (F x))
    (hVolume : ∀ x, |((fderiv ℝ F x).toLinearMap.toMatrix').det| = (m : ℝ))
    (A B : Field) (hA : ∀ i j, Continuous fun x => A x i j) (hB : BoundedField B)
    (a : ℝ) (ha : 0 < a) (hAell : RealElliptic A a)
    (hTransform : ∀ x, let D := (fderiv ℝ F x).toLinearMap.toMatrix'
      Matrix.of (A (torusProjection (F x))) = D * Matrix.of (B (torusProjection x)) * Dᵀ)
    (hRef : ReflectionInvariant 0 B) (hClass03 : ReflectionInvariant 0 B → NoFlatOn B univ) :
    NoFlatOn A univ := by
  rw [noFlatOn_iff_not_flat]
  intro E hE hFlat
  exact (noFlatOn_iff_not_flat B univ).mp (hClass03 hRef) E hE
    ((flat_iff_of_clocked_moving_return m hm F G hF hG hl hr hClock hAngular hReturn hVolume
      A B hA hB a ha hAell hTransform E).mp hFlat)


end PeriodicAcoustic.Class11
