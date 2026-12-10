import PeriodicAcoustic.BlochFormDecomposition
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! The whole-space first-order form domain in the Hilbert graph norm.
The coordinate change preserves values and all three momenta. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace PeriodicAcoustic

abbrev WholeSpaceGraphAmbient := PiLp 2 (fun _ : BlochFormIndex => WholeSpaceL2)

/-- The finite product with its Hilbert norm and the coordinate product
used to define the physical closed form have the same topology. -/
def wholeSpaceGraphChart : WholeSpaceGraphAmbient ≃L[ℂ] WholeSpaceFormData :=
  PiLp.continuousLinearEquiv 2 ℂ _

/-- The closure of smooth compactly supported physical graphs, in Hilbert coordinates. -/
def wholeSpaceGraph : Submodule ℂ WholeSpaceGraphAmbient :=
  wholeSpaceFormSubmodule.comap wholeSpaceGraphChart.toLinearEquiv.toLinearMap

theorem isClosed_wholeSpaceGraph : IsClosed (wholeSpaceGraph : Set WholeSpaceGraphAmbient) := by
  change IsClosed (wholeSpaceGraphChart ⁻¹' wholeSpaceClosedForm)
  exact isClosed_closure.preimage wholeSpaceGraphChart.continuous

instance : CompleteSpace wholeSpaceGraph := isClosed_wholeSpaceGraph.completeSpace_coe

/-- The Hilbert graph and the original closed coordinate submodule represent the same data. -/
def wholeSpaceGraphEquiv : wholeSpaceGraph ≃L[ℂ] wholeSpaceFormSubmodule :=
  wholeSpaceGraphChart.ofSubmodule' wholeSpaceFormSubmodule

/-- Physical coordinates of a vector in the whole-space form domain. -/
def wholeSpaceGraphData : wholeSpaceGraph →L[ℂ] WholeSpaceFormData :=
  wholeSpaceGraphChart.toContinuousLinearMap.comp wholeSpaceGraph.subtypeL

theorem wholeSpaceGraphData_mem (u : wholeSpaceGraph) :
    wholeSpaceGraphData u ∈ wholeSpaceClosedForm := u.property

def wholeSpaceGraphOfData (F : WholeSpaceFormData) (hF : F ∈ wholeSpaceClosedForm) :
    wholeSpaceGraph := ⟨wholeSpaceGraphChart.symm F, hF⟩

@[simp] theorem wholeSpaceGraphData_ofData (F : WholeSpaceFormData) (hF) :
    wholeSpaceGraphData (wholeSpaceGraphOfData F hF) = F := rfl

@[simp] theorem wholeSpaceGraphOfData_data (u : wholeSpaceGraph) :
    wholeSpaceGraphOfData (wholeSpaceGraphData u) (wholeSpaceGraphData_mem u) = u := rfl

/-- Projection onto the physical L² value. -/
def wholeSpaceGraphValue : wholeSpaceGraph →L[ℂ] WholeSpaceL2 :=
  (PiLp.proj 2 _ none).comp wholeSpaceGraph.subtypeL

/-- Projection onto one of the three physical momenta. -/
def wholeSpaceGraphGrad (j : Fin 3) : wholeSpaceGraph →L[ℂ] WholeSpaceL2 :=
  (PiLp.proj 2 _ (some j)).comp wholeSpaceGraph.subtypeL

@[simp] theorem wholeSpaceGraphData_none (u : wholeSpaceGraph) :
    wholeSpaceGraphData u none = wholeSpaceGraphValue u := rfl

@[simp] theorem wholeSpaceGraphData_some (u : wholeSpaceGraph) (j : Fin 3) :
    wholeSpaceGraphData u (some j) = wholeSpaceGraphGrad j u := rfl

theorem wholeSpaceGraph_norm_sq (u : wholeSpaceGraph) :
    ‖u‖ ^ 2 = ‖wholeSpaceGraphValue u‖ ^ 2 + ∑ j, ‖wholeSpaceGraphGrad j u‖ ^ 2 := by
  change ‖u.1‖ ^ 2 = ‖u.1 none‖ ^ 2 + ∑ j : Fin 3, ‖u.1 (some j)‖ ^ 2
  rw [PiLp.norm_eq_sum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two, Fintype.sum_option]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem wholeSpaceGraphValue_injective : Function.Injective wholeSpaceGraphValue := by
  intro u v huv
  have hz : wholeSpaceGraphValue (u - v) = 0 := by simp [huv]
  have h := wholeSpaceForm_zero_of_value_zero (wholeSpaceGraphData (u - v))
    (wholeSpaceGraphData_mem _) hz
  rw [map_sub, sub_eq_zero] at h
  exact Subtype.ext (wholeSpaceGraphChart.injective h)

/-- Smooth compactly supported functions lie in the value range, hence it is dense in L². -/
theorem wholeSpaceGraphValue_denseRange : DenseRange wholeSpaceGraphValue := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := ℂ) (μ := (volume : Measure Phase))
    (p := 2) (by norm_num)).mono
  rintro f ⟨u, hfu, hs, hu⟩
  have hF : wholeSpaceCoreGraphData u hu hs ∈ wholeSpaceClosedForm :=
    subset_closure ⟨u, hu, hs, rfl⟩
  refine ⟨wholeSpaceGraphOfData _ hF, ?_⟩
  apply Lp.ext
  exact (wholeSpaceCoreGraphData_ae u hu hs none).trans hfu.symm

/-- The value of the original closed coordinate submodule also has dense range. -/
theorem wholeSpaceFormSubmodule_value_denseRange :
    DenseRange (fun F : wholeSpaceFormSubmodule => F.1 none) := by
  apply wholeSpaceGraphValue_denseRange.mono
  rintro _ ⟨u, rfl⟩
  exact ⟨⟨wholeSpaceGraphData u, wholeSpaceGraphData_mem u⟩, rfl⟩

end PeriodicAcoustic
