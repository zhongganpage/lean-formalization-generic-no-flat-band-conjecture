import PeriodicAcoustic.Class71OpticalFiniteSliceComm
import PeriodicAcoustic.Class71OpticalSliceRowsOperator
import PeriodicAcoustic.Class37LayeredCoefficientModel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The finite axial matrix identity passes to the full weak graph by
graph convergence and a.e. transverse convergence of each coefficient. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators ENNReal Topology

namespace PeriodicAcoustic.Class71

open Class35 Class37 Class43

attribute [local instance] circleHaarMeasureSpace

private abbrev opticalPanel (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

private def opticalAxialTrunc (J : Finset ℤ) (f : OpticalAxialCoefficients) : OpticalAxialCoefficients :=
  ∑ m ∈ J, lp.single 2 m (f m)

private theorem tendsto_opticalAxialTrunc (f : OpticalAxialCoefficients) :
    Tendsto (fun N => opticalAxialTrunc (opticalPanel N) f) atTop (𝓝 f) := by
  let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  exact (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) f).comp
    tendsto_centeredFourierCutoff_atTop

private theorem opticalAxialSliceCommOperator_trunc
    (a q : C(Cell,ℝ)) (y : TransverseCell) (hS : Summable (opticalAxialSliceCommEnvelope a q))
    (J : Finset ℤ) (f : OpticalAxialCoefficients) (n : ℤ) :
    opticalAxialSliceCommOperator a q y hS (opticalAxialTrunc J f) n =
      ∑ m ∈ J, opticalAxialSliceCommMatrix a q y n m*f m := by
  rw [opticalAxialTrunc,map_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [opticalAxialSliceCommOperator_apply,tsum_eq_single m]
  · simp [lp.single_apply]
  · intro r hr
    simp [lp.single_apply,hr]

private theorem optical_axialBand_support (N : ℕ) (u : formGraph 0) :
    AxialL2SupportedOn (opticalPanel N : Set ℤ) (formGraphValue 0 (axialBandGraphProjection N u)) := by
  intro n hn
  rw [axialBandGraphProjection_value_coeff,
    ite_eq_right (fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h)))]

set_option maxHeartbeats 900000 in
theorem opticalSliceFirstOrderComm_coefficients_ae
    (a q : C(Cell,ℝ)) (hS : Summable (opticalAxialSliceCommEnvelope a q)) (u : formGraph 0) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      opticalSliceCoefficients (opticalAxialFirstOrderCommCLM a q u) y =
        opticalAxialSliceCommOperator a q y hS (opticalSliceCoefficients (formGraphValue 0 u) y) := by
  let X := opticalAxialFirstOrderCommCLM a q
  let f := formGraphValue 0 u
  let uN (N : ℕ) := axialBandGraphProjection N u
  let A (y : TransverseCell) := opticalAxialSliceCommOperator a q y hS
  have hCoeff (n : ℤ) : ∀ᵐ y ∂(volume : Measure TransverseCell),
      transverseSectorForcing n (X u) y = A y (opticalSliceCoefficients f y) n := by
    let P := opticalSectorForcingCLM n
    have hPv : Tendsto (fun N => P (X (uN N))) atTop (𝓝 (P (X u))) :=
      ((P.comp X).continuous.tendsto u).comp (tendsto_axialBandGraphProjection u)
    obtain ⟨j,hj,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hPv).exists_seq_tendsto_ae
    have hFinite (N : ℕ) : ∀ᵐ y ∂(volume : Measure TransverseCell),
        transverseSectorForcing n (X (uN N)) y =
          ∑ m ∈ opticalPanel N, opticalAxialSliceCommMatrix a q y n m*
            transverseSectorForcing m (formGraphValue 0 (uN N)) y :=
      opticalSliceFirstOrderComm_finite_ae a q (opticalPanel N) (uN N) (optical_axialBand_support N u) n
    filter_upwards [ae_all_iff.mpr hFinite,hAE,opticalSliceCoefficients_apply_ae f] with y hFy hLim hy
    let w := opticalSliceCoefficients f y
    have he (N : ℕ) : P (X (uN N)) y = A y (opticalAxialTrunc (opticalPanel N) w) n := by
      change transverseSectorForcing n (X (uN N)) y = _
      rw [hFy N,opticalAxialSliceCommOperator_trunc]
      apply Finset.sum_congr rfl
      intro m hm
      have hm' : |m| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
      change _ * transverseSectorForcing m (formGraphValue 0 (axialBandGraphProjection N u)) y =
        _ * opticalSliceCoefficients f y m
      rw [opticalSectorForcing_axialBand,ite_eq_left hm',hy]
    let _ : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
    let Ev := lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n
    have hR : Tendsto (fun N => A y (opticalAxialTrunc (opticalPanel N) w) n)
        atTop (𝓝 (A y w n)) :=
      ((Ev.comp (A y)).continuous.tendsto w).comp (tendsto_opticalAxialTrunc w)
    have hEq := ((hR.comp hj.tendsto_atTop).congr (fun N => (he (j N)).symm))
    exact tendsto_nhds_unique hLim hEq
  filter_upwards [ae_all_iff.mpr hCoeff,opticalSliceCoefficients_apply_ae (X u)] with y h hy
  apply lp.ext
  funext n
  exact (hy n).trans (h n)

end PeriodicAcoustic.Class71

