import PeriodicAcoustic.AxialSlopeSign
import PeriodicAcoustic.FourierChartPullback
import PeriodicAcoustic.Class39HalfShiftSign
import PeriodicAcoustic.ComplexPhysicalPersistence

/-! Finite physical axial comparisons pass to the weak graph domain
at the half-shifted complex phase. -/

noncomputable section

open Filter Set UnitAddTorus
open scoped BigOperators InnerProductSpace Topology

namespace PeriodicAcoustic.Class48

open Class37 Class39 Class43

attribute [local instance] circleHaarMeasureSpace

/-- The sign of the real axial momentum at phase π on the whole weak graph. -/
def halfShiftGraphSign (u : formGraph 0) : formGraph 0 :=
  fourierSignGraph 0 (fun n => decide (n 0 < 0)) u

theorem halfShiftGraphSign_coeff (u : formGraph 0) (n : Index) :
    mFourierCoeff (formGraphValue 0 (halfShiftGraphSign u)) n =
      (halfShiftSign (n 0):ℂ)*mFourierCoeff (formGraphValue 0 u) n := by
  unfold halfShiftGraphSign
  rw [fourierSignGraph_value_coeff,halfShiftSign]
  by_cases h : n 0 < 0
  · simp [h,not_le.mpr h]
  · simp [h,le_of_not_gt h]

private theorem graph_eq_of_value_coeff_eq {u v : formGraph 0}
    (h : ∀ n, mFourierCoeff (formGraphValue 0 u) n = mFourierCoeff (formGraphValue 0 v) n) : u = v := by
  apply sub_eq_zero.mp
  apply formGraph_zero_of_value_zero 0
  rw [map_sub,sub_eq_zero]
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simpa only [mFourierBasis_repr] using h n

theorem halfShiftGraphSign_isometry : Isometry halfShiftGraphSign := by
  have hsub (u v : formGraph 0) : halfShiftGraphSign (u-v) = halfShiftGraphSign u-halfShiftGraphSign v := by
    apply graph_eq_of_value_coeff_eq
    intro n
    have hc (f g : CellL2) : mFourierCoeff (f-g) n = mFourierCoeff f n-mFourierCoeff g n := by
      simp_rw [← coefficientCLM_apply]
      rw [map_sub]
    simp only [map_sub,hc,halfShiftGraphSign_coeff,mul_sub]
  refine Isometry.of_dist_eq fun u v => ?_
  rw [dist_eq_norm,dist_eq_norm,← hsub]
  exact fourierSignGraph_norm 0 _ _

theorem halfShiftGraphSign_finite_axial (J : Finset ℤ) (u : formGraph 0)
    (hu : AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u)) :
    halfShiftGraphSign u = ∑ r ∈ J, (halfShiftSign r:ℂ) • axialProjection r u := by
  classical
  apply graph_eq_of_value_coeff_eq
  intro n
  rw [halfShiftGraphSign_coeff]
  simp_rw [← coefficientCLM_apply]
  simp only [map_sum,map_smul,coefficientCLM_apply,axialProjection_value_coeff,smul_eq_mul]
  by_cases hn : n 0 ∈ J
  · rw [Finset.sum_eq_single_of_mem (n 0) hn]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
  · rw [hu n hn,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    have hne : n 0 ≠ r := fun h => hn (h.symm ▸ hr)
    simp [hne]

private theorem fourierApprox_axialSupport (u : formGraph 0) (S : Finset Index) :
    AxialL2SupportedOn ((S.image (fun n => n 0) : Finset ℤ) : Set ℤ)
      (formGraphValue 0 (∑ n ∈ S, mFourierCoeff (formGraphValue 0 u) n • phaseGraphMode 0 n)) := by
  classical
  intro n hn
  rw [← coefficientCLM_apply n,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hne : n ≠ m := fun he => hn (he.symm ▸ Finset.mem_image_of_mem (fun q : Index => q 0) hm)
  simp only [map_smul,phaseGraphMode_value,coefficientCLM_apply,← mFourierBasis_repr,
    HilbertBasis.repr_self,lp.single_apply,Pi.single_eq_of_ne hne,smul_zero]

/-- A lower signed bound on finitely many axial rows extends by
Fourier density to every physical weak graph vector. -/
theorem signedGraph_lower_of_finite_axial (P : formGraph 0 →L[ℂ] formGraph 0) (δ : ℝ)
    (h : ∀ (J : Finset ℤ) (u : formGraph 0),
      AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u) →
      δ*‖formGraphValue 0 u‖^2 ≤ (inner ℂ (halfShiftGraphSign u) (P u)).im) :
    ∀ u : formGraph 0, δ*‖formGraphValue 0 u‖^2 ≤ (inner ℂ (halfShiftGraphSign u) (P u)).im := by
  intro u
  classical
  let U (S : Finset Index) := ∑ n ∈ S, mFourierCoeff (formGraphValue 0 u) n • phaseGraphMode 0 n
  have hT : Tendsto U atTop (𝓝 u) := hasSum_phaseGraphMode 0 u
  let L (v : formGraph 0) := δ*‖formGraphValue 0 v‖^2
  let R (v : formGraph 0) := (inner ℂ (halfShiftGraphSign v) (P v)).im
  have hL : Continuous L := continuous_const.mul ((formGraphValue 0).continuous.norm.pow 2)
  have hR : Continuous R := Complex.continuous_im.comp (halfShiftGraphSign_isometry.continuous.inner P.continuous)
  exact le_of_tendsto_of_tendsto' (hL.continuousAt.tendsto.comp hT) (hR.continuousAt.tendsto.comp hT)
    (fun S => h (S.image (fun n => n 0)) (U S) (fourierApprox_axialSupport u S))

/-- The finite-row estimate directly gives a complex injectivity witness. -/
theorem complexPencil_injective_of_finite_signedGraph (P : formGraph 0 →L[ℂ] formGraph 0)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ (J : Finset ℤ) (u : formGraph 0),
      AxialL2SupportedOn (J : Set ℤ) (formGraphValue 0 u) →
      δ*‖formGraphValue 0 u‖^2 ≤ (inner ℂ (halfShiftGraphSign u) (P u)).im) :
    Function.Injective P := by
  apply (injective_iff_map_eq_zero P).mpr
  intro u hu
  have hcoerc := signedGraph_lower_of_finite_axial P δ h u
  rw [hu,inner_zero_right,Complex.zero_im] at hcoerc
  have hm : ‖formGraphValue 0 u‖^2 ≤ 0 := nonpos_of_mul_nonpos_right hcoerc hδ
  have h0 : ‖formGraphValue 0 u‖ = 0 := by nlinarith only [hm,sq_nonneg ‖formGraphValue 0 u‖]
  exact formGraph_zero_of_value_zero 0 u (norm_eq_zero.mp h0)

end PeriodicAcoustic.Class48
