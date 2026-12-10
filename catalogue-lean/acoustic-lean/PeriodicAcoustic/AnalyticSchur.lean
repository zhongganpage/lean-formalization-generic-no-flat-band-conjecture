import PeriodicAcoustic.AnalyticPersistence
import PeriodicAcoustic.SchurKernel
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A locally invertible exterior block of a real-analytic operator family
gives an analytic finite determinant detecting the full block kernel. -/

noncomputable section

open Set

namespace PeriodicAcoustic.Schur

variable {V X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem analyticAt_comp {f : V → (Y →L[ℂ] Z)} {g : V → (X →L[ℂ] Y)} {x : V}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => (f y).comp (g y)) x := by
  let B := (ContinuousLinearMap.compL ℂ X Y Z).bilinearRestrictScalars ℝ
  exact (B.analyticAt_bilinear (f x, g x)).comp (f := fun y => (f y, g y)) (hf.prod hg)

/-- The exterior inverse is needed at the centre of the chart. Its
analyticity throughout a smaller open ball follows from Banach inversion. -/
theorem exists_local_det [CompleteSpace Y] [FiniteDimensional ℂ X]
    (A : V → (X →L[ℂ] X)) (B : V → (Y →L[ℂ] X))
    (C : V → (X →L[ℂ] Y)) (D : V → (Y →L[ℂ] Y))
    (hA : ∀ x, AnalyticAt ℝ A x) (hB : ∀ x, AnalyticAt ℝ B x)
    (hC : ∀ x, AnalyticAt ℝ C x) (hD : ∀ x, AnalyticAt ℝ D x)
    (x : V) (hx : IsUnit (D x)) :
    ∃ U : Set V, x ∈ U ∧ IsOpen U ∧ IsPreconnected U ∧
      ∃ f : V → ℂ, AnalyticOnNhd ℝ f U ∧ ∀ y ∈ U,
        ((∃ v : X × Y, v ≠ 0 ∧
          (A y v.1 + B y v.2, C y v.1 + D y v.2) = 0) ↔ f y = 0) := by
  classical
  change x ∈ D ⁻¹' {d | IsUnit d} at hx
  have hOpen : IsOpen (D ⁻¹' {d | IsUnit d}) :=
    Units.isOpen.preimage (continuous_iff_continuousAt.mpr fun y => (hD y).continuousAt)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hOpen x hx
  let F (y : V) : X →L[ℂ] X := A y - (B y).comp ((Ring.inverse (D y)).comp (C y))
  let b := Module.finBasis ℂ X
  let M (y : V) := LinearMap.toMatrix b b (F y).toLinearMap
  refine ⟨Metric.ball x r, Metric.mem_ball_self hr, Metric.isOpen_ball,
    (convex_ball x r).isPreconnected, fun y => (M y).det, ?_, ?_⟩
  · apply analyticOnNhd_det
    intro i j y hy
    have hinv : AnalyticAt ℝ (fun z => Ring.inverse (D z)) y :=
      ((analyticOnNhd_inverse (𝕜 := ℝ) (A := Y →L[ℂ] Y)) _ (hb hy)).comp (hD y)
    have hF : AnalyticAt ℝ F y :=
      (hA y).sub (analyticAt_comp (hB y) (analyticAt_comp hinv (hC y)))
    let fi := ((b.coord i).toContinuousLinearMap).restrictScalars ℝ
    let ev := (ContinuousLinearMap.apply ℂ X (b j)).restrictScalars ℝ
    convert (fi.analyticAt _).comp ((ev.analyticAt _).comp hF) using 1
    ext z
    simp [M, LinearMap.toMatrix_apply, fi, ev, Module.Basis.coord_apply]
  · intro y hy
    let d := (hb hy : IsUnit (D y)).unit
    have hd : (d : Y →L[ℂ] Y) = D y := (hb hy : IsUnit (D y)).unit_spec
    let e := ContinuousLinearEquiv.ofUnit d
    change _ ↔ (LinearMap.toMatrix b b (F y).toLinearMap).det = 0
    rw [LinearMap.det_toMatrix]
    have he : (F y).toLinearMap =
        Schur.complement (A y).toLinearMap (B y).toLinearMap (C y).toLinearMap e.toLinearEquiv := by
      unfold F
      rw [← hd, Ring.inverse_unit]
      rfl
    rw [he, ← hd]
    exact Schur.exists_nonzero_solution_iff_det_eq_zero (A y).toLinearMap
      (B y).toLinearMap (C y).toLinearMap e.toLinearEquiv

end PeriodicAcoustic.Schur
