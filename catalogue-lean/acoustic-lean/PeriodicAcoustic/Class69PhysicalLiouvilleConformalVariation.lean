import PeriodicAcoustic.Class69TransportedSliceConformalVariation

/-! The literal Liouville principal coefficient retains distinct
marked conformal classes after the triangular mass transport. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped Matrix ContDiff

namespace PeriodicAcoustic.Class69

open Class35 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The source's independently layered axial entry and its actual
Liouville transverse principal block. -/
def liouvillePrincipalField (a b₁ b₂ u v : UnitAddCircle → ℝ) (d : ℝ) : Field :=
  fun x => Matrix.diagonal ![
    a (x 0)*(u (x 1)+v (x 2)),
    b₁ (x 0)+b₂ (x 0)*(d+v (x 2)),
    b₁ (x 0)+b₂ (x 0)*(d-u (x 1))]

private theorem diagonal_inverse_of_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i, f i ≠ 0) :
    (Matrix.diagonal f)⁻¹ = Matrix.diagonal (fun i => (f i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq] using mul_inv_cancel₀ (hf i)
  · simp only [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

private theorem liouvillePrincipal_positive_entries
    (a b₁ b₂ u v : UnitAddCircle → ℝ) (d : ℝ)
    (ha : ∀ z, 0 < a z) (hb₁ : ∀ z, 0 < b₁ z) (hb₂ : ∀ z, 0 < b₂ z)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (huD : ∀ z, u z < d)
    (x : Cell) :
    ∀ i : Fin 3, 0 < (![a (x 0)*(u (x 1)+v (x 2)),
      b₁ (x 0)+b₂ (x 0)*(d+v (x 2)),b₁ (x 0)+b₂ (x 0)*(d-u (x 1))] : Fin 3 → ℝ) i := by
  have hd := (hu (x 1)).trans (huD (x 1))
  intro i
  fin_cases i
  · exact mul_pos (ha _) (add_pos (hu _) (hv _))
  · exact add_pos (hb₁ _) (mul_pos (hb₂ _) (add_pos hd (hv _)))
  · exact add_pos (hb₁ _) (mul_pos (hb₂ _) (sub_pos.mpr (huD _)))

theorem liouvillePrincipalField_det_isUnit
    (a b₁ b₂ u v : UnitAddCircle → ℝ) (d : ℝ)
    (ha : ∀ z, 0 < a z) (hb₁ : ∀ z, 0 < b₁ z) (hb₂ : ∀ z, 0 < b₂ z)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (huD : ∀ z, u z < d)
    (x : Cell) :
    IsUnit (Matrix.of (liouvillePrincipalField a b₁ b₂ u v d x)).det := by
  apply isUnit_iff_ne_zero.mpr
  change (Matrix.diagonal _).det ≠ 0
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    (liouvillePrincipal_positive_entries a b₁ b₂ u v d ha hb₁ hb₂ hu hv huD x i).ne'

theorem liouvillePrincipalField_sourceSliceMetric
    (a b₁ b₂ u v : UnitAddCircle → ℝ) (d : ℝ)
    (ha : ∀ z, 0 < a z) (hb₁ : ∀ z, 0 < b₁ z) (hb₂ : ∀ z, 0 < b₂ z)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (huD : ∀ z, u z < d)
    (t : ℝ) (z : TransversePhase) :
    TriangularMassChart.sourceSliceMetric (liouvillePrincipalField a b₁ b₂ u v d) t z =
      (liouvilleTransverseBlock (b₁ t) (b₂ t) d (u (z 0)) (v (z 1)))⁻¹ := by
  let x := torusProjection (sliceLift t z)
  let f : Fin 3 → ℝ := ![a (x 0)*(u (x 1)+v (x 2)),
    b₁ (x 0)+b₂ (x 0)*(d+v (x 2)),b₁ (x 0)+b₂ (x 0)*(d-u (x 1))]
  let e : Fin 2 → ℝ := ![b₁ t+b₂ t*(d+v (z 1)),b₁ t+b₂ t*(d-u (z 0))]
  have hf (i : Fin 3) : f i ≠ 0 :=
    (liouvillePrincipal_positive_entries a b₁ b₂ u v d ha hb₁ hb₂ hu hv huD x i).ne'
  have he (i : Fin 2) : e i ≠ 0 := by
    fin_cases i
    · exact hf 1
    · exact hf 2
  change ((Matrix.diagonal f)⁻¹).submatrix Fin.succ Fin.succ = (Matrix.diagonal e)⁻¹
  rw [diagonal_inverse_of_nonzero f hf,diagonal_inverse_of_nonzero e he]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem liouvillePrincipalField_no_marked_conformal_map_transported
    {ρ : ℝ → ℝ → ℝ → ℝ} (C : TriangularMassChart ρ) {g : Cell → ℝ}
    (D : MassChartDisplacements g C.coordinateMap) (hg : ∀ x, 0 < g x)
    (a b₁ b₂ u v : UnitAddCircle → ℝ) (d : ℝ)
    (ha : ∀ z, 0 < a z) (hb₁ : ∀ z, 0 < b₁ z) (hb₂ : ∀ z, 0 < b₂ z)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) (huD : ∀ z, u z < d)
    (huS : ContDiff ℝ ∞ (fun x : ℝ => u x)) (hvS : ContDiff ℝ ∞ (fun x : ℝ => v x))
    (t₁ t₂ : ℝ) (hChange : b₁ t₁/b₂ t₁ < b₁ t₂/b₂ t₂) :
    ¬ ∃ F : TransversePhase → TransversePhase,
      MarkedPlaneMetricMap F
        (C.physicalSliceMetric D (liouvillePrincipalField a b₁ b₂ u v d) t₁)
        (C.physicalSliceMetric D (liouvillePrincipalField a b₁ b₂ u v d) t₂) := by
  let U (x : ℝ) := u x
  let V (x : ℝ) := v x
  let s (t : ℝ) := d+b₁ t/b₂ t
  have hs (t : ℝ) (x : ℝ) : U x < s t := (huD x).trans
    (lt_add_of_pos_right _ (div_pos (hb₁ t) (hb₂ t)))
  have hpos (t : ℝ) : 0 < s t := (hu 0).trans (hs t 0)
  have hV (t : ℝ) (y : ℝ) : 0 < s t+V y := add_pos (hpos t) (hv y)
  have hUper : Function.Periodic U 1 := by
    intro x
    change u ((x+1:ℝ):UnitAddCircle) = u x
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hVper : Function.Periodic V 1 := by
    intro x
    change v ((x+1:ℝ):UnitAddCircle) = v x
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  let P (t : ℝ) := liouvilleFirstAxis U (s t) huS hUper (hs t)
  let Q (t : ℝ) := liouvilleSecondAxis V (s t) hvS hVper (hV t)
  let B := liouvillePrincipalField a b₁ b₂ u v d
  have hB := liouvillePrincipalField_det_isUnit a b₁ b₂ u v d ha hb₁ hb₂ hu hv huD
  have hNorm (t : ℝ) (z : TransversePhase) :
      ∃ c : ℝ, 0 < c ∧
        productPlaneMetric (P t) (Q t) z = c • TriangularMassChart.sourceSliceMetric B t z := by
    obtain ⟨c,hc,hcM⟩ := liouvilleTransverseBlock_inverse_conformal
      (b₁ t) (b₂ t) d (U (z 0)) (V (z 1)) (hb₁ t) (hb₂ t) (huD _)
      (add_pos ((hu 0).trans (huD 0)) (hv _))
    refine ⟨c,hc,?_⟩
    rw [liouvillePrincipalField_sourceSliceMetric a b₁ b₂ u v d ha hb₁ hb₂ hu hv huD t z, hcM]
    change Matrix.diagonal ![(Real.sqrt (s t-U (z 0)))^2,(Real.sqrt (s t+V (z 1)))^2] = _
    rw [Real.sq_sqrt (sub_nonneg.mpr (hs t (z 0)).le),Real.sq_sqrt (hV t (z 1)).le]
  have hNe : (Q t₂).length/(P t₂).length ≠ (Q t₁).length/(P t₁).length :=
    (liouvilleMarkedModulus_strict_decrease U V huS.continuous hvS.continuous
      (fun x => hu x) (fun y => hv y) (hpos t₁) (add_lt_add_right hChange d) (hs t₁)).ne
  exact C.no_marked_conformal_map_between_transported_product_slices D B t₁ t₂
    (P t₁) (Q t₁) (P t₂) (Q t₂) (fun z => hB _) (fun z => hB _) hg (hNorm t₁) (hNorm t₂) hNe

end PeriodicAcoustic.Class69

