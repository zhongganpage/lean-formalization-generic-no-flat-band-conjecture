import PeriodicAcoustic.FlatAngularFourier
import PeriodicAcoustic.AngularGaugeCommutation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Apply the constant angular product rule to the actual smooth periodic algebra. -/

noncomputable section

open UnitAddTorus
open scoped ContDiff BigOperators Matrix

namespace PeriodicAcoustic.AngularBlocks

def smoothPeriodicAlgebra : Subalgebra ℂ (Cell → ℂ) where
  carrier := { f | SmoothPeriodicScalar f }
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Phase => (0 : ℂ))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change SmoothPeriodicScalar f at hf
    change SmoothPeriodicScalar g at hg
    change SmoothPeriodicScalar (fun x => f x + g x)
    exact ContDiff.add hf hg
  one_mem' := by
    change ContDiff ℝ ∞ (fun _ : Phase => (1 : ℂ))
    exact contDiff_const
  mul_mem' {f g} hf hg := by
    change SmoothPeriodicScalar f at hf
    change SmoothPeriodicScalar g at hg
    change SmoothPeriodicScalar (fun x => f x * g x)
    exact ContDiff.mul hf hg
  algebraMap_mem' c := by
    change ContDiff ℝ ∞ (fun _ : Phase => c)
    exact contDiff_const

abbrev SmoothPeriodic := ↥smoothPeriodicAlgebra

private def coordinateDerivation (j : Fin 3) : Derivation ℂ SmoothPeriodic SmoothPeriodic where
  toLinearMap := {
    toFun f := ⟨coordinateDeriv j f, f.property.coordinateDerivative j⟩
    map_add' f g := by
      apply Subtype.ext
      funext x
      change coordinateDeriv j (fun y => f.val y + g.val y) x = coordinateDeriv j f x + coordinateDeriv j g x
      have h := (f.property.hasDerivAt_translate x j 0).add (g.property.hasDerivAt_translate x j 0)
      simpa only [coordinateShift_zero, add_zero, coordinateDeriv, Pi.add_def] using h.deriv
    map_smul' c f := by
      apply Subtype.ext
      funext x
      change coordinateDeriv j (fun y => c * f.val y) x = c * coordinateDeriv j f x
      have h := (f.property.hasDerivAt_translate x j 0).const_mul c
      simpa only [coordinateShift_zero, add_zero, coordinateDeriv] using h.deriv
  }
  map_one_eq_zero' := by
    apply Subtype.ext
    funext x
    change coordinateDeriv j (fun _ => 1) x = 0
    exact deriv_const _ _
  leibniz' f g := by
    apply Subtype.ext
    funext x
    change coordinateDeriv j (fun y => f.val y * g.val y) x =
      f.val x * coordinateDeriv j g x + g.val x * coordinateDeriv j f x
    have h := (f.property.hasDerivAt_translate x j 0).mul (g.property.hasDerivAt_translate x j 0)
    simpa only [coordinateShift_zero, add_zero, coordinateDeriv, Pi.mul_def, mul_comm, add_comm] using h.deriv

private theorem coordinate_second_derivatives_commute {f : Cell → ℂ}
    (hf : SmoothPeriodicScalar f) (i j : Fin 3) (x : Cell) :
    coordinateDeriv i (coordinateDeriv j f) x = coordinateDeriv j (coordinateDeriv i f) x := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  let F : Phase → ℂ := f ∘ torusProjection
  have hf' : ContDiff ℝ ∞ F := hf
  have hLift (i : Fin 3) : coordinateDeriv i f ∘ torusProjection = fun t => fderiv ℝ F t (coordinateUnit i) :=
    funext fun t => coordinateDeriv_lift hf t i
  rw [coordinateDeriv_lift (hf.coordinateDerivative j), coordinateDeriv_lift (hf.coordinateDerivative i), hLift, hLift]
  have hd : Differentiable ℝ (fderiv ℝ F) :=
    (contDiff_infty_iff_fderiv.mp hf').2.differentiable (by simp)
  rw [fderiv_clm_apply (hd y) (differentiableAt_const (coordinateUnit j)),
    fderiv_clm_apply (hd y) (differentiableAt_const (coordinateUnit i))]
  simp only [fderiv_const_apply, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hf'.contDiffAt.isSymmSndFDerivAt (by simp) (coordinateUnit i) (coordinateUnit j)

/-- On actual smooth periodic functions, compatible constant angular
quantizations commute after every Bloch shift. -/
theorem flat_smooth_angular_quantizations_commute
    (K L : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsSymm) (hL : L.IsSymm)
    (k : Fin 2 → ℂ) (U V : SmoothPeriodic) (E : ℂ)
    (hGrad : ∀ x, K *ᵥ angularGradient V x = L *ᵥ angularGradient U x) :
    let D (i : Fin 2) := (-Complex.I) • coordinateDerivation i.castSucc
    let P (i : Fin 2) := gaugedDerivative (D i) (k i)
    Commute (constantAngularKinetic K P - E • potentialMultiplication U)
      (constantAngularKinetic L P - E • potentialMultiplication V) := by
  intro D P
  have hD (i j : Fin 2) (u : SmoothPeriodic) : D i (D j u) = D j (D i u) := by
    have h : coordinateDerivation i.castSucc (coordinateDerivation j.castSucc u) =
        coordinateDerivation j.castSucc (coordinateDerivation i.castSucc u) := by
      apply Subtype.ext
      funext x
      exact coordinate_second_derivatives_commute u.property i.castSucc j.castSucc x
    simp only [D, Derivation.smul_apply, Derivation.map_smul_of_tower, h]
  apply flat_gauged_quantizations_commute K L hK hL D hD k U V E
  funext i
  apply Subtype.ext
  funext x
  have h := congrFun (hGrad x) i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
  change K i 0 * coordinateDeriv 0 V x + K i 1 * coordinateDeriv 1 V x =
    L i 0 * coordinateDeriv 0 U x + L i 1 * coordinateDeriv 1 U x at h
  change K i 0 * (-Complex.I * coordinateDeriv 0 V x) + K i 1 * (-Complex.I * coordinateDeriv 1 V x) =
    L i 0 * (-Complex.I * coordinateDeriv 0 U x) + L i 1 * (-Complex.I * coordinateDeriv 1 U x)
  linear_combination (-Complex.I) * h

end PeriodicAcoustic.AngularBlocks

