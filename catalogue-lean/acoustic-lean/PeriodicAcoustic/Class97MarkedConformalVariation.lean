import PeriodicAcoustic.Class97GraphMarkProfiles
import PeriodicAcoustic.Class69TransportedSliceConformalVariation

/-! Distinct marked conformal moduli for the actual two graph slices. -/

noncomputable section

open UnitAddTorus Set
open scoped Matrix ContDiff

namespace PeriodicAcoustic.Class97

open Class69
open private identity_markedPlaneMetricMap from PeriodicAcoustic.Class69TransportedSliceConformalVariation

def graphMarkedAxis (r : ℝ) (hr : |r| ≤ 1/20) (sign : ℝ)
    (hSign : sign = 1 ∨ sign = -1) : PositiveMarkedAxis where
  profile x := Real.sqrt (graphAspectProfile r sign x)
  smooth := (graphAspectProfile_smooth r hr sign hSign).sqrt
    (fun x => (graphAspectProfile_pos r hr sign hSign x).ne')
  positive x := Real.sqrt_pos.mpr (graphAspectProfile_pos r hr sign hSign x)
  periodic x := congrArg Real.sqrt (graphAspectProfile_periodic r sign x)

private def unitMarkedAxis : PositiveMarkedAxis where
  profile _ := 1
  smooth := contDiff_const
  positive _ := zero_lt_one
  periodic _ := rfl

def literalGraphSliceMetric (r t : ℝ) (h : Cell → ℝ) : PlaneMetric :=
  fun z => ((fieldMatrix (literalGraphTensor r h) (torusProjection (sliceLift t z)))⁻¹).submatrix Fin.succ Fin.succ

private theorem literalGraphSliceMetric_product (r : ℝ) (hr : |r| ≤ 1/20)
    (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x)
    (t sign : ℝ) (hSign : sign = 1 ∨ sign = -1)
    (hphase : fourier 1 (t : UnitAddCircle) = (sign : ℂ)) :
    MarkedPlaneMetricMap id (productPlaneMetric (graphMarkedAxis r hr sign hSign) unitMarkedAxis)
      (literalGraphSliceMetric r t h) := by
  apply identity_markedPlaneMetricMap
  intro z
  let x := torusProjection (sliceLift t z)
  obtain ⟨m, hm, he⟩ := literalGraphTensor_inverse_angular r (hr.trans_lt (by norm_num)) h hh hpos x
  refine ⟨m,hm,?_⟩
  rw [show literalGraphSliceMetric r t h z = _ from he]
  have hAsp := literalGraphAspect_eq_profile r hr h hh hpos x (z 0) sign rfl hSign hphase
  rw [hAsp]
  congr 1
  unfold productPlaneMetric
  apply congrArg Matrix.diagonal
  ext i
  fin_cases i
  · change _ = Real.sqrt (graphAspectProfile r sign (z 0)) ^ 2
    rw [Real.sq_sqrt (graphAspectProfile_pos r hr sign hSign (z 0)).le]
    rfl
  · norm_num [unitMarkedAxis]

/-- The physical slices with axial phase characters +1 and -1 have
different conformal moduli in the original marking. -/
theorem literalGraphSlices_no_marked_conformal_map
    (r : ℝ) (hr : |r| ≤ 1/20) (h : Cell → ℝ) (hh : TransverseFunction h) (hpos : ∀ x, 0 < h x)
    (t u : ℝ) (ht : fourier 1 (t : UnitAddCircle) = 1) (hu : fourier 1 (u : UnitAddCircle) = -1) :
    ¬ ∃ F, MarkedPlaneMetricMap F (literalGraphSliceMetric r t h) (literalGraphSliceMetric r u h) := by
  let p := graphMarkedAxis r hr 1 (Or.inl rfl)
  let q := graphMarkedAxis r hr (-1) (Or.inr rfl)
  have hP := literalGraphSliceMetric_product r hr h hh hpos t 1 (Or.inl rfl) (by simpa using ht)
  have hQ := literalGraphSliceMetric_product r hr h hh hpos u (-1) (Or.inr rfl) (by simpa using hu)
  have hprofiles (x : ℝ) : p.profile x < q.profile x :=
    Real.sqrt_lt_sqrt (graphAspectProfile_pos r hr 1 (Or.inl rfl) x).le (graphAspectProfile_strict r hr x)
  have hlength : p.length < q.length :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      p.smooth.continuous.continuousOn q.smooth.continuous.continuousOn
      (fun x _ => (hprofiles x).le) ⟨0, left_mem_Icc.mpr zero_le_one, hprofiles 0⟩
  have hunit : unitMarkedAxis.length = 1 := by simp [PositiveMarkedAxis.length, unitMarkedAxis]
  rintro ⟨F,hF⟩
  have hQinv := hQ.inverse contDiff_id (fun _ _ => rfl) (fun _ => rfl)
  have hc := hQinv.comp (hF.comp hP)
  have hsame := hc.product_ratio_eq p unitMarkedAxis q unitMarkedAxis
  rw [hunit] at hsame
  apply hlength.ne
  apply inv_injective
  simpa only [one_div] using hsame.symm

end PeriodicAcoustic.Class97
