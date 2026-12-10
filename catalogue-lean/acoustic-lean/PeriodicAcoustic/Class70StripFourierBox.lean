import PeriodicAcoustic.Class70StripFourierContour
import PeriodicAcoustic.Class70StretchedStrip
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Iterating the horizontal contour shift over the three physical
coordinates of the periodic cell. -/

noncomputable section

open Set MeasureTheory Filter
open scoped Interval BigOperators

namespace PeriodicAcoustic.Class70

def stripUnitIntervalMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure stripUnitIntervalMeasure where
  measure_univ := by simp [stripUnitIntervalMeasure,Real.volume_Ioc]

def stripHeightLift (s : Fin 3 → ℝ) (t : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun j => (t j : ℂ)+(s j : ℂ)*Complex.I

theorem stripHeightLift_im (s t : Fin 3 → ℝ) (j : Fin 3) :
    (stripHeightLift s t j).im = s j := by
  simp [stripHeightLift,Complex.add_im,Complex.mul_im]

def stripBoxIntegral (F : (Fin 3 → ℂ) → ℂ) (s : Fin 3 → ℝ) : ℂ :=
  ∫ t : Fin 3 → ℝ, F (stripHeightLift s t) ∂Measure.pi (fun _ => stripUnitIntervalMeasure)

private theorem integrable_stripHeightLift
    (F : (Fin 3 → ℂ) → ℂ) (w s : Fin 3 → ℝ)
    (hs : ∀ i, |s i| < w i) (hF : ContinuousOn F (coordinateStrip w)) :
    Integrable (fun t => F (stripHeightLift s t)) (Measure.pi (fun _ => stripUnitIntervalMeasure)) := by
  have hC : Continuous (stripHeightLift s) := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).add continuous_const
  have hMap : MapsTo (stripHeightLift s) univ (coordinateStrip w) := by
    intro t _ i
    rw [stripHeightLift_im]
    exact hs i
  have hFn : Continuous (fun t => F (stripHeightLift s t)) :=
    continuousOn_univ.mp (hF.comp hC.continuousOn hMap)
  have hK : IsCompact (Icc (0 : Fin 3 → ℝ) 1) := isCompact_Icc
  have hInt : IntegrableOn (fun t => F (stripHeightLift s t)) (Icc (0 : Fin 3 → ℝ) 1) :=
    hFn.continuousOn.integrableOn_compact hK
  have hSubset : (univ.pi (fun _ : Fin 3 => Ioc (0 : ℝ) 1)) ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
    intro t ht
    exact ⟨fun i => ((mem_univ_pi.mp ht i).1.le),fun i => (mem_univ_pi.mp ht i).2⟩
  have hz := hInt.mono_set hSubset
  change Integrable _ ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict _) at hz
  rw [Measure.restrict_pi_pi] at hz
  exact hz

private def stripComplexLine (i : Fin 3) (u : Fin 2 → ℂ) (z : ℂ) : Fin 3 → ℂ :=
  i.insertNth z u

private theorem analyticAt_stripComplexLine (i : Fin 3) (u : Fin 2 → ℂ) (z : ℂ) :
    AnalyticAt ℂ (stripComplexLine i u) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [stripComplexLine,Fin.insertNth_apply_same]
    change AnalyticAt ℂ (id : ℂ → ℂ) z
    exact analyticAt_id
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simpa only [stripComplexLine,Fin.insertNth_apply_succAbove] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => u k) z)

/-- The box integral can be shifted separately in any one coordinate. -/
theorem stripBoxIntegral_shift_coordinate
    (F : (Fin 3 → ℂ) → ℂ) (w s t : Fin 3 → ℝ) (i : Fin 3)
    (hs : ∀ j, |s j| < w j) (ht : ∀ j, |t j| < w j)
    (hzero : s i = 0) (hSame : ∀ j ≠ i, s j = t j)
    (hF : AnalyticOnNhd ℂ F (coordinateStrip w))
    (hPer : ∀ z ∈ coordinateStrip w, F (z+Pi.single i 1) = F z) :
    stripBoxIntegral F s = stripBoxIntegral F t := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  let μ := stripUnitIntervalMeasure
  let ν := Measure.pi (fun _ : Fin 2 => μ)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure stripUnitIntervalMeasure)
  let : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin 3 => μ)) (μ.prod ν) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) i
  have hC : ContinuousOn F (coordinateStrip w) := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hFub (r : Fin 3 → ℝ) (hr : ∀ j, |r j| < w j) :
      stripBoxIntegral F r = ∫ u : Fin 2 → ℝ, ∫ x : ℝ, F (stripHeightLift r (e.symm (x,u))) ∂μ ∂ν := by
    have hi := integrable_stripHeightLift F w r hr hC
    change (∫ z, F (stripHeightLift r z) ∂Measure.pi (fun _ : Fin 3 => μ)) = _
    rw [← he.symm.integral_comp e.symm.measurableEmbedding (fun z => F (stripHeightLift r z))]
    exact integral_prod_symm _ ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi)
  rw [hFub s hs,hFub t ht]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  let v (k : Fin 2) : ℂ := (u k : ℂ)+(s (i.succAbove k) : ℂ)*Complex.I
  let f := F ∘ stripComplexLine i v
  have hLine (z : ℂ) (hz : |z.im| < w i) : stripComplexLine i v z ∈ coordinateStrip w := by
    intro j
    by_cases heq : j = i
    · subst j
      simpa only [stripComplexLine,Fin.insertNth_apply_same] using hz
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq heq
      simpa [stripComplexLine,v,Complex.add_im,Complex.mul_im] using hs (i.succAbove k)
  have hf : DifferentiableOn ℂ f {z | |z.im| < w i} := by
    intro z hz
    exact (((hF _ (hLine z hz)).comp (f := stripComplexLine i v) (x := z)
      (analyticAt_stripComplexLine i v z)).differentiableAt).differentiableWithinAt
  have hp (z : ℂ) (hz : |z.im| < w i) : f (z+1) = f z := by
    have hAdd : stripComplexLine i v (z+1) = stripComplexLine i v z+Pi.single i 1 := by
      funext j
      by_cases heq : j = i
      · subst j
        simp [stripComplexLine]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq heq
        simp [stripComplexLine]
    exact congrArg F hAdd |>.trans (hPer _ (hLine z hz))
  have hEval (r : Fin 3 → ℝ) (hr : ∀ j ≠ i, r j = s j) (x : ℝ) :
      F (stripHeightLift r (e.symm (x,u))) = f ((x : ℂ)+(r i : ℂ)*Complex.I) := by
    apply congrArg F
    funext j
    by_cases heq : j = i
    · subst j
      simp [e,stripHeightLift,stripComplexLine,MeasurableEquiv.piFinSuccAbove_symm_apply]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq heq
      simp [e,stripHeightLift,stripComplexLine,v,MeasurableEquiv.piFinSuccAbove_symm_apply,
        hr _ (Fin.succAbove_ne i k)]
  simp only [hEval s (fun _ _ => rfl),hEval t (fun j hj => (hSame j hj).symm),
    hzero,Complex.ofReal_zero,zero_mul,add_zero,μ,stripUnitIntervalMeasure]
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    periodicStrip_intervalIntegral_eq_shift f (w i) (t i) (ht i) hf hp

end PeriodicAcoustic.Class70
