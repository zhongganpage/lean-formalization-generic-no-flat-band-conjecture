import PeriodicAcoustic.Class71OpticalTorusSign
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The harmonic half-density pullback preserves the mass on almost
every physical axial circle. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate InnerProductSpace

namespace PeriodicAcoustic.Class71

open Class37 Class43

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem opticalCellNormSq_integrable (f : CellL2) :
    Integrable (fun x => ‖f x‖^2) (volume : Measure Cell) :=
  (L2.integrable_inner (𝕜 := ℂ) f f).re.congr
    (Eventually.of_forall (fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm))

def opticalFibreMass (f : CellL2) (y : TransverseCell) : ℝ :=
  ∫ t : UnitAddCircle, ‖f (axialCirclePoint t y)‖^2

private def opticalCellDecomp : Cell ≃ᵐ UnitAddCircle × TransverseCell :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0

private theorem opticalCellDecomp_measurePreserving :
    MeasurePreserving opticalCellDecomp (volume : Measure Cell)
      ((volume : Measure UnitAddCircle).prod (volume : Measure TransverseCell)) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0

private theorem opticalCellDecomp_symm (t : UnitAddCircle) (y : TransverseCell) :
    opticalCellDecomp.symm (t,y) = axialCirclePoint t y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [opticalCellDecomp,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]
  · simp [opticalCellDecomp,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,axialCirclePoint]

theorem opticalFibreMass_integrable (f : CellL2) :
    Integrable (opticalFibreMass f) (volume : Measure TransverseCell) := by
  have h := ((opticalCellDecomp_measurePreserving.symm opticalCellDecomp).integrable_comp_emb
    opticalCellDecomp.symm.measurableEmbedding).mpr (opticalCellNormSq_integrable f)
  change Integrable (fun y => ∫ t : UnitAddCircle, ‖f (axialCirclePoint t y)‖^2) _
  simpa only [Function.comp_apply,opticalCellDecomp_symm] using h.integral_prod_right

theorem opticalFibreMass_ae_slice_integrable (f : CellL2) :
    ∀ᵐ y ∂(volume : Measure TransverseCell),
      Integrable (fun t : UnitAddCircle => ‖f (axialCirclePoint t y)‖^2) volume := by
  have h := ((opticalCellDecomp_measurePreserving.symm opticalCellDecomp).integrable_comp_emb
    opticalCellDecomp.symm.measurableEmbedding).mpr (opticalCellNormSq_integrable f)
  simpa only [Function.comp_apply,opticalCellDecomp_symm] using h.prod_left_ae

theorem opticalFibreMass_setIntegral (f : CellL2) {S : Set TransverseCell} (hS : MeasurableSet S) :
    (∫ y in S, opticalFibreMass f y) = ∫ x in transversePoint ⁻¹' S, ‖f x‖^2 := by
  let T := transversePoint ⁻¹' S
  have hT : MeasurableSet T := (continuous_pi (fun j => continuous_apply j.succ)).measurable hS
  let F := T.indicator (fun x => ‖f x‖^2)
  have hF := (opticalCellNormSq_integrable f).indicator hT
  have hE := opticalCellDecomp_measurePreserving.symm opticalCellDecomp
  have hFp := (hE.integrable_comp_emb opticalCellDecomp.symm.measurableEmbedding).mpr hF
  rw [← integral_indicator hS,← integral_indicator hT]
  change _ = ∫ x, F x
  rw [← hE.integral_comp opticalCellDecomp.symm.measurableEmbedding F,
    integral_prod_symm (fun z => F (opticalCellDecomp.symm z)) hFp]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    have hin (t : UnitAddCircle) : transversePoint (axialCirclePoint t y) = y := by
      funext j
      rfl
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      simp only [opticalFibreMass,opticalCellDecomp_symm,F,T,Set.mem_preimage,hin,hy,indicator_of_mem]
    · rw [Set.indicator_of_notMem hy]
      simp only [opticalCellDecomp_symm,F,T,Set.mem_preimage,hin,hy,not_false_eq_true,
        indicator_of_notMem,integral_zero])

theorem HarmonicAxialOpticalSignData.pullback_fibreMass {b : C(Cell,ℝ)}
    (D : HarmonicAxialOpticalSignData b) (f : CellL2) :
    opticalFibreMass (D.U f) =ᵐ[volume] opticalFibreMass f := by
  let F := displacementMap D.forward
  let J (x : Cell) := opticalHarmonicTorusValue b x/b x
  have hNorm : ∀ᵐ x ∂(volume : Measure Cell), ‖D.U f x‖^2 = J x*‖f (F x)‖^2 := by
    filter_upwards [D.hU f,D.P.phase_unit] with x hu hz
    have h1 : (Complex.normSq (D.P.phase x) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self,hz]
    have h2 : Complex.normSq (D.P.phase x) = 1 := by exact_mod_cast h1
    rw [Complex.normSq_eq_norm_sq] at h2
    rw [hu,norm_mul,norm_mul,mul_pow,mul_pow,h2,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,D.hgSq]
  have hY (x : Cell) : transversePoint (F x) = transversePoint x :=
    funext (D.hTransverse x)
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (opticalFibreMass_integrable (D.U f)) (opticalFibreMass_integrable f)
  intro S hS _
  rw [opticalFibreMass_setIntegral (D.U f) hS,opticalFibreMass_setIntegral f hS]
  let T := transversePoint ⁻¹' S
  have hT : MeasurableSet T := (continuous_pi (fun j => continuous_apply j.succ)).measurable hS
  let g := T.indicator (fun x => ‖f x‖^2)
  have hInt := D.hInt (fun x => (g x : ℂ))
  change (∫ x, (g x : ℂ)) = ∫ x, (J x : ℂ)*(g (F x) : ℂ) at hInt
  simp only [← Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_inj] at hInt
  rw [← integral_indicator hT,← integral_indicator hT]
  change (∫ x, T.indicator (fun x => ‖D.U f x‖^2) x) = ∫ x, g x
  rw [hInt]
  apply integral_congr_ae
  filter_upwards [hNorm] with x hx
  have hmem : F x ∈ T ↔ x ∈ T := by
    change transversePoint (F x) ∈ S ↔ transversePoint x ∈ S
    rw [hY]
  by_cases hxT : x ∈ T
  · rw [Set.indicator_of_mem hxT,show g (F x) = ‖f (F x)‖^2 from Set.indicator_of_mem (hmem.mpr hxT) _]
    exact hx
  · rw [Set.indicator_of_notMem hxT,show g (F x) = 0 from Set.indicator_of_notMem (mt hmem.mp hxT) _,
      mul_zero]

end PeriodicAcoustic.Class71

