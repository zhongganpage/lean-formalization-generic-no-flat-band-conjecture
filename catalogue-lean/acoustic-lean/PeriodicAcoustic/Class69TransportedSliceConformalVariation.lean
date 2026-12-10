import PeriodicAcoustic.Class69MarkedPlaneMetric

/-! The actual transported principal symbols retain marked conformal
variation between their physical axial slices. -/

noncomputable section

open scoped ContDiff Matrix

namespace PeriodicAcoustic.Class69

open Class35 Class43

namespace TriangularMassChart

variable {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ) {g : Cell → ℝ}
  (D : MassChartDisplacements g C.coordinateMap)

def sourceSliceMetric (B : Field) (t : ℝ) : PlaneMetric :=
  fun z => ((Matrix.of (B (torusProjection (sliceLift t z))))⁻¹).submatrix Fin.succ Fin.succ

def physicalSliceMetric (B : Field) (t : ℝ) : PlaneMetric :=
  sourceSliceMetric (massTransportedField D.forward D.inverse B g) (C.axial.map t)

theorem sliceInverse_markedPlaneMetricMap (B : Field) (t : ℝ)
    (hB : ∀ z, IsUnit (Matrix.of (B (torusProjection (sliceLift t z)))).det)
    (hg : ∀ x, 0 < g x) :
    MarkedPlaneMetricMap (C.sliceInverse D t) (C.physicalSliceMetric D B t)
      (sourceSliceMetric B t) := by
  refine ⟨C.sliceInverse_contDiff D t,C.sliceInverse_lattice D t,?_⟩
  intro z
  let x := torusProjection (sliceLift t (C.sliceInverse D t z))
  let P := planeJacobian (C.sliceInverse D t) z
  have h := C.transported_inverse_slice_metric D B t z
    (hB (C.sliceInverse D t z)) (hg x).ne'
  have he : C.physicalSliceMetric D B t z = g x • (Pᵀ*sourceSliceMetric B t (C.sliceInverse D t z)*P) :=
    h
  refine ⟨(g x)⁻¹,inv_pos.mpr (hg x),?_⟩
  rw [he,smul_smul,inv_mul_cancel₀ (hg x).ne',one_smul]

theorem sliceForward_markedPlaneMetricMap (B : Field) (t : ℝ)
    (hB : ∀ z, IsUnit (Matrix.of (B (torusProjection (sliceLift t z)))).det)
    (hg : ∀ x, 0 < g x) :
    MarkedPlaneMetricMap (C.sliceForward D t) (sourceSliceMetric B t)
      (C.physicalSliceMetric D B t) :=
  (C.sliceInverse_markedPlaneMetricMap D B t hB hg).inverse
    (C.sliceForward_contDiff D t) (C.sliceForward_lattice D t)
    (C.sliceInverse_leftInverse D t)

private theorem identity_markedPlaneMetricMap {A B : PlaneMetric}
    (h : ∀ z, ∃ w : ℝ, 0 < w ∧ B z = w • A z) : MarkedPlaneMetricMap id A B := by
  refine ⟨contDiff_id,fun _ _ => rfl,fun z => ?_⟩
  obtain ⟨w,hw,he⟩ := h z
  refine ⟨w,hw,?_⟩
  simpa only [id_eq,planeJacobian_id,Matrix.transpose_one,one_mul,mul_one] using he

/-- A change in the source product aspect ratio survives the literal
mass chart, even allowing independent marked planar reparametrizations
and arbitrary positive conformal factors on the two physical slices. -/
theorem no_marked_conformal_map_between_transported_product_slices (B : Field) (t₁ t₂ : ℝ)
    (p q P Q : PositiveMarkedAxis)
    (hB₁ : ∀ z, IsUnit (Matrix.of (B (torusProjection (sliceLift t₁ z)))).det)
    (hB₂ : ∀ z, IsUnit (Matrix.of (B (torusProjection (sliceLift t₂ z)))).det)
    (hg : ∀ x, 0 < g x)
    (hNorm₁ : ∀ z, ∃ a : ℝ, 0 < a ∧ productPlaneMetric p q z = a • sourceSliceMetric B t₁ z)
    (hNorm₂ : ∀ z, ∃ a : ℝ, 0 < a ∧ productPlaneMetric P Q z = a • sourceSliceMetric B t₂ z)
    (hDistinct : Q.length/P.length ≠ q.length/p.length) :
    ¬ ∃ F : TransversePhase → TransversePhase,
      MarkedPlaneMetricMap F (C.physicalSliceMetric D B t₁) (C.physicalSliceMetric D B t₂) := by
  rintro ⟨F,hF⟩
  have h₁ := identity_markedPlaneMetricMap hNorm₁
  have h₂ := identity_markedPlaneMetricMap hNorm₂
  have hB₁' := C.sliceForward_markedPlaneMetricMap D B t₁ hB₁ hg
  have hB₂' := C.sliceInverse_markedPlaneMetricMap D B t₂ hB₂ hg
  have hInv := h₁.inverse contDiff_id (fun _ _ => rfl) (fun _ => rfl)
  have hf := h₂.comp (hB₂'.comp (hF.comp (hB₁'.comp hInv)))
  exact hDistinct (hf.product_ratio_eq p q P Q)

end TriangularMassChart

end PeriodicAcoustic.Class69

