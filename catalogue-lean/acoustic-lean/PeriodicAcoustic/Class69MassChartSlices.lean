import PeriodicAcoustic.Class69PhysicalTransverseMetric

/-! A triangular mass chart restricts to a smooth marked diffeomorphism
on each axial slice, with the derivative appearing in the inverse metric. -/

noncomputable section

open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class69

open Class35 Class43

def sliceLift (t : ℝ) (z : TransversePhase) : Phase := Fin.cases t z

def sliceProjection (z : Phase) : TransversePhase := fun i => z i.succ

@[simp] theorem sliceProjection_sliceLift (t : ℝ) (z : TransversePhase) :
    sliceProjection (sliceLift t z) = z :=
  rfl

private def sliceLiftLinear : TransversePhase →L[ℝ] Phase :=
  ContinuousLinearMap.pi (Fin.cases 0 (fun i => ContinuousLinearMap.proj i))

private def sliceProjectionLinear : Phase →L[ℝ] TransversePhase :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

private theorem sliceLift_hasFDerivAt (t : ℝ) (z : TransversePhase) :
    HasFDerivAt (sliceLift t) sliceLiftLinear z := by
  apply hasFDerivAt_pi.mpr
  refine Fin.cases ?_ (fun i => ?_)
  · exact hasFDerivAt_const t z
  · exact hasFDerivAt_apply i z

private theorem sliceLift_contDiff (t : ℝ) : ContDiff ℝ ∞ (sliceLift t) := by
  apply contDiff_pi.mpr
  exact Fin.cases contDiff_const (fun i => contDiff_apply ℝ ℝ i)

private theorem sliceLiftLinear_single (j : Fin 2) :
    sliceLiftLinear (Pi.single j 1) = Pi.single j.succ 1 := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [sliceLiftLinear]
  · by_cases h : k = j
    · subst k
      simp [sliceLiftLinear]
    · simp [sliceLiftLinear,Pi.single_eq_of_ne h,Pi.single_eq_of_ne (fun e => h (Fin.succ_inj.mp e))]

private theorem restrict_displacementLift_deriv (χ : Fin 3 → Cell → ℝ)
    (hχ : SmoothDisplacement χ) (t : ℝ) (z : TransversePhase) :
    (fderiv ℝ (sliceProjection ∘ displacementLift χ ∘ sliceLift t) z).toLinearMap.toMatrix' =
      (Matrix.of (displacementMatrix χ (torusProjection (sliceLift t z)))).submatrix
        Fin.succ Fin.succ := by
  let L := fderiv ℝ (displacementLift χ) (sliceLift t z)
  have h := (sliceProjectionLinear.hasFDerivAt.comp (sliceLift t z)
    (hχ.lift.differentiable (by simp) (sliceLift t z)).hasFDerivAt).comp z
      (sliceLift_hasFDerivAt t z)
  have hf : HasFDerivAt (sliceProjection ∘ displacementLift χ ∘ sliceLift t)
      ((sliceProjectionLinear.comp L).comp sliceLiftLinear) z := h
  rw [hf.fderiv]
  ext i j
  rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, Matrix.of_apply,← hχ.deriv_toMatrix,
    LinearMap.toMatrix'_apply]
  change L (sliceLiftLinear (Pi.single j 1)) i.succ = L (Pi.single j.succ 1) i.succ
  rw [sliceLiftLinear_single]

private theorem slice_displacementLift_lattice (χ : Fin 3 → Cell → ℝ) (t : ℝ)
    (n : Fin 2 → ℤ) (z : TransversePhase) :
    (sliceProjection ∘ displacementLift χ ∘ sliceLift t) (fun i => (n i:ℝ)+z i) =
      fun i => (n i:ℝ)+(sliceProjection ∘ displacementLift χ ∘ sliceLift t) z i := by
  let m : Index := Fin.cases 0 n
  have h : sliceLift t (fun i => (n i:ℝ)+z i) = latticeEmbedding m + sliceLift t z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change t = (0:ℤ)+t
      simp
    · rfl
  funext i
  change displacementLift χ (sliceLift t (fun i => (n i:ℝ)+z i)) i.succ =
    (n i:ℝ)+displacementLift χ (sliceLift t z) i.succ
  rw [h,displacementLift_equivariant]
  rfl

namespace TriangularMassChart

variable {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ) {g : Cell → ℝ}
  (D : MassChartDisplacements g C.coordinateMap)

def sliceForward (t : ℝ) : TransversePhase → TransversePhase :=
  sliceProjection ∘ displacementLift D.forward ∘ sliceLift t

def sliceInverse (t : ℝ) : TransversePhase → TransversePhase :=
  sliceProjection ∘ displacementLift D.inverse ∘ sliceLift (C.axial.map t)

theorem sliceForward_lift (t : ℝ) (z : TransversePhase) :
    sliceLift (C.axial.map t) (C.sliceForward D t z) = displacementLift D.forward (sliceLift t z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [D.forward_eq]
    rfl
  · rfl

theorem sliceInverse_lift (t : ℝ) (z : TransversePhase) :
    sliceLift t (C.sliceInverse D t z) = displacementLift D.inverse (sliceLift (C.axial.map t) z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [C.inverse_lift_axial D]
    exact (C.axial.map.symm_apply_apply t).symm
  · rfl

theorem sliceInverse_leftInverse (t : ℝ) :
    Function.LeftInverse (C.sliceInverse D t) (C.sliceForward D t) := by
  intro z
  change sliceProjection (displacementLift D.inverse
    (sliceLift (C.axial.map t) (C.sliceForward D t z))) = z
  rw [C.sliceForward_lift D,D.left,sliceProjection_sliceLift]

theorem sliceInverse_rightInverse (t : ℝ) :
    Function.RightInverse (C.sliceInverse D t) (C.sliceForward D t) := by
  intro z
  change sliceProjection (displacementLift D.forward (sliceLift t (C.sliceInverse D t z))) = z
  rw [C.sliceInverse_lift D,D.right,sliceProjection_sliceLift]

theorem sliceForward_contDiff (t : ℝ) : ContDiff ℝ ∞ (C.sliceForward D t) :=
  sliceProjectionLinear.contDiff.comp (D.smooth_forward.lift.comp (sliceLift_contDiff t))

theorem sliceInverse_contDiff (t : ℝ) : ContDiff ℝ ∞ (C.sliceInverse D t) :=
  sliceProjectionLinear.contDiff.comp (D.smooth_inverse.lift.comp (sliceLift_contDiff _))

theorem sliceForward_lattice (t : ℝ) (n : Fin 2 → ℤ) (z : TransversePhase) :
    C.sliceForward D t (fun i => (n i:ℝ)+z i) = fun i => (n i:ℝ)+C.sliceForward D t z i :=
  slice_displacementLift_lattice D.forward t n z

theorem sliceInverse_lattice (t : ℝ) (n : Fin 2 → ℤ) (z : TransversePhase) :
    C.sliceInverse D t (fun i => (n i:ℝ)+z i) = fun i => (n i:ℝ)+C.sliceInverse D t z i :=
  slice_displacementLift_lattice D.inverse _ n z

theorem sliceInverse_deriv_matrix (t : ℝ) (z : TransversePhase) :
    (fderiv ℝ (C.sliceInverse D t) z).toLinearMap.toMatrix' =
      (Matrix.of (displacementMatrix D.inverse (torusProjection (sliceLift (C.axial.map t) z)))).submatrix
        Fin.succ Fin.succ :=
  restrict_displacementLift_deriv D.inverse D.smooth_inverse _ z

/-- The lower inverse block on the physical slice is the original
slice metric pulled back by the actual marked planar inverse. -/
theorem transported_inverse_slice_metric (B : Field) (t : ℝ) (z : TransversePhase)
    (hB : IsUnit (Matrix.of (B (torusProjection (sliceLift t (C.sliceInverse D t z))))).det)
    (hg : g (torusProjection (sliceLift t (C.sliceInverse D t z))) ≠ 0) :
    let y := torusProjection (sliceLift (C.axial.map t) z)
    let x := torusProjection (sliceLift t (C.sliceInverse D t z))
    let P := (fderiv ℝ (C.sliceInverse D t) z).toLinearMap.toMatrix'
    ((Matrix.of (massTransportedField D.forward D.inverse B g y))⁻¹).submatrix Fin.succ Fin.succ =
      g x • (Pᵀ * ((Matrix.of (B x))⁻¹).submatrix Fin.succ Fin.succ * P) := by
  dsimp only
  have hx : displacementMap D.inverse (torusProjection (sliceLift (C.axial.map t) z)) =
      torusProjection (sliceLift t (C.sliceInverse D t z)) := by
    rw [← displacementLift_descends, C.sliceInverse_lift D]
  have h := C.transported_inverse_transverse_metric D B
    (torusProjection (sliceLift (C.axial.map t) z)) (by rwa [hx]) (by rwa [hx])
  rw [C.sliceInverse_deriv_matrix D]
  simpa only [hx] using h

end TriangularMassChart

end PeriodicAcoustic.Class69

