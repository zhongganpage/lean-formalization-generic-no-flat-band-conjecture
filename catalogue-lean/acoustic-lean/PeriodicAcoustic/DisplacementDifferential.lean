import PeriodicAcoustic.DisplacementCharacters
import PeriodicAcoustic.SmoothScalarConductivity
import PeriodicAcoustic.TorusJacobian

/-! The ordinary Jacobian of the lift y ↦ y + χ(πy), in physical lattice coordinates. -/

noncomputable section

open MeasureTheory UnitAddTorus Set
open scoped ContDiff

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

def displacementLift (χ : Fin 3 → Cell → ℝ) (y : Phase) : Phase :=
  fun i => y i + χ i (torusProjection y)

def displacementMatrix (χ : Fin 3 → Cell → ℝ) : Field :=
  fun x i j => (if i = j then 1 else 0) + realCoordinateDeriv j (χ i) x

def displacementJacobian (χ : Fin 3 → Cell → ℝ) (x : Cell) : ℝ :=
  |Matrix.det (displacementMatrix χ x)|

def SmoothDisplacement (χ : Fin 3 → Cell → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (χ i ∘ torusProjection)

theorem SmoothDisplacement.complex_coord {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) (i : Fin 3) :
    SmoothPeriodicScalar (fun x => (χ i x : ℂ)) := Complex.ofRealCLM.contDiff.comp (hχ i)

theorem displacementLift_descends (χ : Fin 3 → Cell → ℝ) (y : Phase) :
    torusProjection (displacementLift χ y) = displacementMap χ (torusProjection y) := by
  rfl

theorem displacementLift_equivariant (χ : Fin 3 → Cell → ℝ) : LatticeEquivariant (displacementLift χ) := by
  intro n y
  have hp : torusProjection (latticeEmbedding n + y) = torusProjection y := by
    funext i
    change (((n i : ℝ) + y i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle)
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n i, by simp⟩, zero_add]
  funext i
  simp only [displacementLift, hp, Pi.add_apply, add_assoc]

theorem SmoothDisplacement.lift {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) :
    ContDiff ℝ ∞ (displacementLift χ) :=
  contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i).add (hχ i)

theorem SmoothDisplacement.map_continuous {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) :
    Continuous (displacementMap χ) := by
  apply torusProjection_quotient.continuous_iff.mpr
  exact (show (displacementMap χ ∘ torusProjection) = torusProjection ∘ displacementLift χ from
    funext fun y => (displacementLift_descends χ y).symm) ▸
    (torusProjection_quotient.continuous.comp hχ.lift.continuous)

theorem SmoothDisplacement.matrix_complex {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ)
    (x : Cell) (i j : Fin 3) :
    (displacementMatrix χ x i j : ℂ) = (if i = j then 1 else 0) +
      coordinateDeriv j (fun y => (χ i y : ℂ)) x := by
  rw [coordinateDeriv_ofReal _ (hχ.complex_coord i)]
  simp only [displacementMatrix, Complex.ofReal_add]
  split <;> simp

theorem SmoothDisplacement.matrix_continuous {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ)
    (i j : Fin 3) : Continuous (fun x => displacementMatrix χ x i j) := by
  have h := ((hχ.complex_coord i).coordinateDerivative j).continuous
  rw [coordinateDeriv_ofReal _ (hχ.complex_coord i)] at h
  exact continuous_const.add (Complex.continuous_re.comp h)

theorem SmoothDisplacement.deriv_toMatrix {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) (y : Phase) :
    (fderiv ℝ (displacementLift χ) y).toLinearMap.toMatrix' = displacementMatrix χ (torusProjection y) := by
  let L (i : Fin 3) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) +
    fderiv ℝ (χ i ∘ torusProjection) y
  have hd : HasFDerivAt (displacementLift χ) (ContinuousLinearMap.pi L) y := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (hasFDerivAt_apply i y).add (((hχ i).differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [hd.fderiv]
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change coordinateUnit j i + fderiv ℝ (χ i ∘ torusProjection) y (coordinateUnit j) =
    (if i=j then 1 else 0) + realCoordinateDeriv j (χ i) (torusProjection y)
  have h := coordinateDeriv_lift (hχ.complex_coord i) y j
  rw [coordinateDeriv_ofReal _ (hχ.complex_coord i)] at h
  have hc : fderiv ℝ ((fun x : Cell => (χ i x : ℂ)) ∘ torusProjection) y =
      Complex.ofRealCLM.comp (fderiv ℝ (χ i ∘ torusProjection) y) :=
    (Complex.ofRealCLM.hasFDerivAt.comp y
      (((hχ i).differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
  rw [hc] at h
  change (realCoordinateDeriv j (χ i) (torusProjection y) : ℂ) =
    (fderiv ℝ (χ i ∘ torusProjection) y (coordinateUnit j) : ℝ) at h
  rw [Complex.ofReal_injective h]
  by_cases ij : i = j <;> simp [coordinateUnit, ij]

theorem SmoothDisplacement.abs_det {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) (y : Phase) :
    |(fderiv ℝ (displacementLift χ) y).det| = displacementJacobian χ (torusProjection y) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', hχ.deriv_toMatrix]
  rfl

theorem SmoothDisplacement.jacobian_continuous {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ) :
    Continuous (displacementJacobian χ) := by
  apply torusProjection_quotient.continuous_iff.mpr
  have he : displacementJacobian χ ∘ torusProjection = fun y => |(fderiv ℝ (displacementLift χ) y).det| :=
    funext fun x => (hχ.abs_det x).symm
  rw [he]
  exact (ContinuousLinearMap.continuous_det.comp (contDiff_infty_iff_fderiv.mp hχ.lift).2.continuous).abs

theorem SmoothDisplacement.integral_substitution {χ : Fin 3 → Cell → ℝ} (hχ : SmoothDisplacement χ)
    (hb : Function.Bijective (displacementLift χ)) (g : Cell → ℂ) :
    (∫ x, g x) = ∫ x, (displacementJacobian χ x : ℂ)*g (displacementMap χ x) :=
  torus_integral_substitution _ hb (displacementLift_equivariant χ) _
    (fun y => (hχ.lift.differentiable (by simp) y).hasFDerivAt) _ _ (displacementLift_descends χ)
    hχ.abs_det g

theorem inverse_displacement_jacobian {χ ψ : Fin 3 → Cell → ℝ}
    (hχ : SmoothDisplacement χ) (hψ : SmoothDisplacement ψ)
    (hl : Function.LeftInverse (displacementLift ψ) (displacementLift χ)) (x : Cell) :
    displacementJacobian χ x * displacementJacobian ψ (displacementMap χ x) = 1 := by
  obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective x
  let Φ := displacementLift χ
  let Ψ := displacementLift ψ
  have hcomp := (hψ.lift.differentiable (by simp) (Φ y)).hasFDerivAt.comp y
    (hχ.lift.differentiable (by simp) y).hasFDerivAt
  have hid : displacementLift ψ ∘ displacementLift χ = id := funext hl
  rw [hid] at hcomp
  have he := hcomp.unique (hasFDerivAt_id y)
  have hprod : (fderiv ℝ Ψ (Φ y)).det * (fderiv ℝ Φ y).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
    have hLin : (fderiv ℝ Ψ (Φ y)).toLinearMap.comp (fderiv ℝ Φ y).toLinearMap = LinearMap.id :=
      congrArg (fun f : Phase →L[ℝ] Phase => f.toLinearMap) he
    rw [hLin,LinearMap.det_id]
  rw [← displacementLift_descends, ← hχ.abs_det, ← hψ.abs_det, mul_comm, ← abs_mul, hprod, abs_one]

end PeriodicAcoustic
