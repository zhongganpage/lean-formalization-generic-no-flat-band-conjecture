import PeriodicAcoustic.Class70Class49LayeredExample

/-! The explicit moving shape is a finite-Fourier tensor, with the
original Class 49 axial harmonics retained exactly. -/

noncomputable section

open UnitAddTorus Matrix
open scoped BigOperators Matrix

namespace PeriodicAcoustic.Class70

open Class31

theorem class49Alpha_finiteRealFourier : FiniteRealFourier Class49.alpha := by
  let b := (FiniteRealFourier.const 1).sub (FiniteRealFourier.cosMode (Class49.g 0 1 0))
  let B := (FiniteRealFourier.const 1).sub (FiniteRealFourier.cosMode (Class49.g 0 1 1))
  exact ((((FiniteRealFourier.const 1).add ((FiniteRealFourier.const (3/5)).mul b)).add
    ((FiniteRealFourier.const (1/20)).mul B)).add
    ((FiniteRealFourier.const (49/50)).mul (FiniteRealFourier.cosMode (Class49.g 2 0 1)))).add
    (b.mul (((FiniteRealFourier.const (3/10)).mul (FiniteRealFourier.cosMode (Class49.g 1 1 0))).add
      ((FiniteRealFourier.const (1/5)).mul (FiniteRealFourier.sinMode (Class49.g 1 1 1)))))

private theorem class49LayeredShape_finiteRealFourier (η : ℝ) (i j : Fin 2) :
    FiniteRealFourier (fun x : Cell => class49LayeredShape η (x 0) i j) := by
  have hχ : (fun x : Cell => (fourier 1 (x 0)).re) =
      fun x => (mFourier (Class49.g 1 0 0) x).re := by
    funext x
    simp [mFourier,Class49.g,Fin.prod_univ_three]
  have hc : FiniteRealFourier (fun x : Cell => η*(fourier 1 (x 0)).re) := by
    rw [show (fun x : Cell => η*(fourier 1 (x 0)).re) =
      (fun x => η*(mFourier (Class49.g 1 0 0) x).re) from
        congrArg (fun f : Cell → ℝ => fun x => η*f x) hχ]
    exact (FiniteRealFourier.const η).mul (FiniteRealFourier.cosMode (Class49.g 1 0 0))
  fin_cases i <;> fin_cases j
  · simpa [class49LayeredShape] using (FiniteRealFourier.const 1).add hc
  · simpa [class49LayeredShape] using (FiniteRealFourier.const 0)
  · simpa [class49LayeredShape] using (FiniteRealFourier.const 0)
  · simpa [class49LayeredShape] using (FiniteRealFourier.const 1).sub hc

theorem class49MovingShapeField_finiteRealFourier (η d ν : ℝ) (i j : Fin 3) :
    FiniteRealFourier (fun x => class49MovingShapeField η d ν x i j) :=
  finiteRealFourier_stretchedLayeredMatchedField_one Class49.alpha (fun _ _ => 0)
    (class49LayeredShape η) d ν 0 class49Alpha_finiteRealFourier
    (fun _ => FiniteRealFourier.const 0) (class49LayeredShape_finiteRealFourier η)
    (fun _ _ => FiniteRealFourier.const 0) i j

end PeriodicAcoustic.Class70
