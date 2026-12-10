import PeriodicAcoustic.Class37ShellGeometry

/-! Lebesgue change of variables for the shifted free shells and the
associated periodized exceptional phase sets. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace PeriodicAcoustic.Class37

open Class43

/-- A free shell and one of its translates in the original momentum
coordinates of a constant transverse principal matrix. -/
def transverseShellPair (M : Matrix (Fin 2) (Fin 2) ℝ) (e L : ℝ) (w : TransversePhase) :
    Set TransversePhase :=
  {x | |transverseQuadratic M x-e| ≤ L ∧ |transverseQuadratic M (x+w)-e| ≤ L}

theorem transverseShellPair_measurable (M : Matrix (Fin 2) (Fin 2) ℝ)
    (e L : ℝ) (w : TransversePhase) : MeasurableSet (transverseShellPair M e L w) := by
  have h := transverseQuadratic_continuous M
  have h₁ : Continuous fun x => |transverseQuadratic M x-e| := (h.sub continuous_const).abs
  have h₂ : Continuous fun x => |transverseQuadratic M (x+w)-e| :=
    ((h.comp (continuous_id.add continuous_const)).sub continuous_const).abs
  exact (isClosed_le h₁ continuous_const).measurableSet.inter
    (isClosed_le h₂ continuous_const).measurableSet

private def squareRadius (u : TransversePhase) : ℝ := u 0^2+u 1^2

private def squaredRadiusShellPair (e L : ℝ) (w : TransversePhase) : Set TransversePhase :=
  {x | |squareRadius x-e| ≤ L ∧ |squareRadius (x+w)-e| ≤ L}

private def alignmentMatrix (w : TransversePhase) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![w 0/r, w 1/r; -(w 1/r), w 0/r]

private theorem alignmentMatrix_apply (w : TransversePhase) (r : ℝ) (x : TransversePhase) :
    Matrix.toLin' (alignmentMatrix w r) x =
      ![(w 0/r)*x 0+(w 1/r)*x 1, -(w 1/r)*x 0+(w 0/r)*x 1] := by
  ext i
  fin_cases i <;> simp [alignmentMatrix,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem alignmentMatrix_area (w : TransversePhase) {r : ℝ} (hr : 0 < r)
    (hw : squareRadius w = r^2) :
    LinearMap.det (Matrix.toLin' (alignmentMatrix w r)) = 1 := by
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',Matrix.det_fin_two]
  simp only [alignmentMatrix,Matrix.cons_val_zero,Matrix.of_apply,Matrix.cons_val_one]
  unfold squareRadius at hw
  field_simp [hr.ne']
  nlinarith only [hw]

private theorem alignmentMatrix_radius (w : TransversePhase) {r : ℝ} (hr : 0 < r)
    (hw : squareRadius w = r^2) (u : TransversePhase) :
    squareRadius (Matrix.toLin' (alignmentMatrix w r) u) = squareRadius u := by
  rw [alignmentMatrix_apply]
  unfold squareRadius at hw ⊢
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  field_simp [hr.ne']
  linear_combination ((u 0)^2+(u 1)^2)*hw

private theorem alignmentMatrix_shift (w : TransversePhase) {r : ℝ} (hr : 0 < r)
    (hw : squareRadius w = r^2) : Matrix.toLin' (alignmentMatrix w r) w = ![r,0] := by
  rw [alignmentMatrix_apply]
  unfold squareRadius at hw
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (w 0/r)*w 0+(w 1/r)*w 1 = r
    field_simp [hr.ne']
    nlinarith only [hw]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change -(w 1/r)*w 0+(w 0/r)*w 1 = 0
    ring

private theorem volume_squaredRadiusShellPair (e L : ℝ) (w : TransversePhase) {r : ℝ}
    (hr : 0 < r) (hw : squareRadius w = r^2) :
    volume (squaredRadiusShellPair e L w) = volume (axisAnnularOverlap e L r) := by
  let R := Matrix.toLin' (alignmentMatrix w r)
  let P := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  let K := axisAnnularOverlap e L r
  have hK := axisAnnularOverlap_measurable e L r
  have hEq : squaredRadiusShellPair e L w = R ⁻¹' (P ⁻¹' K) := by
    ext x
    change (|squareRadius x-e| ≤ L ∧ |squareRadius (x+w)-e| ≤ L) ↔ (P (R x)) ∈ K
    have h₁ := alignmentMatrix_radius w hr hw x
    have h₂ := alignmentMatrix_radius w hr hw (x+w)
    rw [map_add,alignmentMatrix_shift w hr hw] at h₂
    change squareRadius (R x) = _ at h₁
    change squareRadius (R x + ![r,0]) = _ at h₂
    change _ ↔ |(R x 0)^2+(R x 1)^2-e| ≤ L ∧ |(R x 0+r)^2+(R x 1)^2-e| ≤ L
    rw [← h₁,← h₂]
    simp only [squareRadius,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]
  have hR : LinearMap.det R = 1 := alignmentMatrix_area w hr hw
  rw [hEq,Measure.addHaar_preimage_linearMap volume (hR.trans_ne one_ne_zero),hR,
    inv_one,abs_one,ENNReal.ofReal_one,one_mul]
  exact (volume_preserving_piFinTwo (fun _ => ℝ)).measure_preimage hK.nullMeasurableSet

/-- The exact area conversion uses the transformed displacement length
`sqrt (wᵀ M w)` and the Jacobian `sqrt det M`. -/
theorem volume_transverseShellPair_eq_axis (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    (e L : ℝ) (w : TransversePhase) (hw : 0 < transverseQuadratic M w) :
    volume (transverseShellPair M e L w) =
      ENNReal.ofReal (Real.sqrt M.det)⁻¹ *
        volume (axisAnnularOverlap e L (Real.sqrt (transverseQuadratic M w))) := by
  let T := Matrix.toLin' (ellipseCholesky M)
  have hQ (u : TransversePhase) : squareRadius (T u) = transverseQuadratic M u := by
    simpa only [T,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,squareRadius] using
      ellipseCholesky_norm_sq M hMsym hM hdet.le u
  have hEq : transverseShellPair M e L w = T ⁻¹' squaredRadiusShellPair e L (T w) := by
    ext x
    simp only [transverseShellPair,squaredRadiusShellPair,mem_ofPred_eq,mem_preimage,← map_add T,hQ]
  have hT : LinearMap.det T = Real.sqrt M.det := ellipseCholesky_det M hM
  have hs : 0 < Real.sqrt M.det := Real.sqrt_pos.2 hdet
  have hs' : 0 < Real.sqrt (transverseQuadratic M w) := Real.sqrt_pos.2 hw
  have hTw : squareRadius (T w) = (Real.sqrt (transverseQuadratic M w))^2 :=
    (hQ w).trans (Real.sq_sqrt hw.le).symm
  rw [hEq,Measure.addHaar_preimage_linearMap volume (hT.trans_ne hs.ne'),hT,
    abs_of_nonneg (inv_nonneg.mpr hs.le),volume_squaredRadiusShellPair _ _ _ hs' hTw]

/-- The uniform (L^{3/2}) bound for the anisotropic overlap. -/
theorem volume_transverseShellPair_le (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    (e : ℝ) {L : ℝ} (hL : 0 ≤ L) (w : TransversePhase) (hw : 0 < transverseQuadratic M w) :
    volume (transverseShellPair M e L w) ≤
      ENNReal.ofReal (4*L*Real.sqrt (2*L)/(Real.sqrt M.det * Real.sqrt (transverseQuadratic M w))) := by
  rw [volume_transverseShellPair_eq_axis M hMsym hM hdet e L w hw]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt M.det)⁻¹ *
        ENNReal.ofReal (4*L*Real.sqrt (2*L)/Real.sqrt (transverseQuadratic M w)) := by
      gcongr
      exact volume_axisAnnularOverlap_le e (Real.sqrt_pos.2 hw) hL
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1
      ring

/-- At high energy the phase measure of a fixed translated shell pair
decays explicitly at the inverse square-root rate. -/
theorem volume_periodized_transverseShellPair_le_high (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (hM : 0 < M 0 0) (hdet : 0 < M.det)
    {p e L : ℝ} (hp : 0 < p) (he : 0 < e) (hL : 0 ≤ L) (s w : TransversePhase)
    (hw : 0 < transverseQuadratic M w)
    (hcut : 2*(L+(Real.sqrt (transverseQuadratic M w)/2+L/Real.sqrt (transverseQuadratic M w))^2) ≤ e) :
    volume (transversePeriodizedSet p s (transverseShellPair M e L w)) ≤
      ENNReal.ofReal (4*L^2/(Real.sqrt M.det * Real.sqrt (transverseQuadratic M w) * Real.sqrt (e/2))) := by
  refine (transversePeriodizedSet_volume_le hp s (transverseShellPair_measurable M e L w)).trans ?_
  rw [volume_transverseShellPair_eq_axis M hMsym hM hdet e L w hw]
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt M.det)⁻¹ *
        ENNReal.ofReal (4*L^2/(Real.sqrt (transverseQuadratic M w)*Real.sqrt (e/2))) := by
      gcongr
      exact volume_axisAnnularOverlap_le_high (Real.sqrt_pos.2 hw) hL he hcut
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      congr 1
      ring

end PeriodicAcoustic.Class37
