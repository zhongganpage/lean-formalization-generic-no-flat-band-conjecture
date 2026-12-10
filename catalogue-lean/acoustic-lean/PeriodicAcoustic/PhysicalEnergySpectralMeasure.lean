import PeriodicAcoustic.PhysicalMeasureDecomposition
import PeriodicAcoustic.ResolventSpectralAtom
import PeriodicAcoustic.FiniteFibreEnergies
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Absolute continuity away from flat levels for the scalar spectral
measures of the Euclidean divergence-form operator. -/

noncomputable section

open Set MeasureTheory

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

variable (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
  (hs : ∀ x i j, A x i j = A x j i) (v : WholeSpaceL2)

private theorem wholeResolventVectorMeasure_zero :
    wholeResolventVectorMeasure A hA a ha hell hs v {0} = 0 := by
  unfold wholeResolventVectorMeasure
  exact scalarSpectralMeasure_zero_of_injective _ _ _ (wholeSpaceResolvent_injective A hA a ha hell)

private theorem wholeResolventVectorMeasure_null_of_no_zero {S : Set ℝ} (hS : MeasurableSet S)
    (h₀ : 0 ∉ S) (hnull : volume S = 0) (hflat : ∀ r ∈ S, ¬ Flat A (r⁻¹-1)) :
    wholeResolventVectorMeasure A hA a ha hell hs v S = 0 := by
  let μ := wholeResolventVectorMeasure A hA a ha hell hs v
  have : IsFiniteMeasure μ := by unfold μ wholeResolventVectorMeasure; infer_instance
  have : μ.InnerRegularCompactLTTop := by
    unfold μ wholeResolventVectorMeasure scalarSpectralMeasure
    exact Measure.InnerRegularCompactLTTop.map_of_continuous continuous_subtype_val
  change μ S = 0
  rw [hS.measure_eq_iSup_isCompact μ]
  apply ENNReal.iSup_eq_zero.mpr
  intro K
  apply ENNReal.iSup_eq_zero.mpr
  intro hKS
  apply ENNReal.iSup_eq_zero.mpr
  intro hK
  exact wholeResolventVectorMeasure_compact_null_off_flat A hA a ha hell hs v hK (fun h => h₀ (hKS h))
    (measure_mono_null hKS hnull) (fun r hr => hflat r (hKS hr))

/-- Scalar spectral measure in physical energy coordinates. The shifted
inverse construction gives the change of variable \(E=r^{-1}-1\), and
injectivity gives zero measure at the unused point \(r=0\). -/
def physicalEnergySpectralMeasure : Measure ℝ :=
  (wholeResolventVectorMeasure A hA a ha hell hs v).map (fun r => r⁻¹-1)

/-- Tests by the powers of the physical reference resolvent give the
moments of the same whole-space operator on the original vector. -/
theorem physicalEnergySpectralMeasure_resolvent_moment (n : ℕ) :
    ∫ E, ((E+1)⁻¹)^n ∂physicalEnergySpectralMeasure A hA a ha hell hs v =
      (inner ℂ v (((wholeSpaceResolvent A hA a ha hell)^n) v)).re := by
  have hf : Measurable (fun r : ℝ => r⁻¹-1) := measurable_inv.comp measurable_id |>.sub_const 1
  have hg : Measurable (fun E : ℝ => ((E+1)⁻¹)^n) := ((measurable_id.add_const 1).inv).pow_const n
  rw [physicalEnergySpectralMeasure, integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [sub_add_cancel,inv_inv]
  exact integral_pow_scalarSpectralMeasure _ _ _ _

/-- A null Borel set containing no flat energy has zero physical measure. -/
theorem physicalEnergySpectralMeasure_null_off_flat {N : Set ℝ} (hN : MeasurableSet N)
    (hn : volume N = 0) (hflat : ∀ E ∈ N, ¬ Flat A E) :
    physicalEnergySpectralMeasure A hA a ha hell hs v N = 0 := by
  let f (r : ℝ) := r⁻¹-1
  let S := f ⁻¹' N
  have hf : Measurable f := measurable_inv.comp measurable_id |>.sub_const 1
  rw [physicalEnergySpectralMeasure, Measure.map_apply hf hN]
  change wholeResolventVectorMeasure A hA a ha hell hs v S = 0
  let D := N \ {(-1 : ℝ)}
  let g (E : ℝ) := (E+1)⁻¹
  have hD : volume D = 0 := measure_mono_null sdiff_subset hn
  have hder : DifferentiableOn ℝ g D := by
    intro E hE
    exact ((differentiableAt_id.add_const 1).inv (by
      intro hx
      exact hE.2 (by simpa using (show E = -1 by linarith)))).differentiableWithinAt
  have hsubset : S \ {0} ⊆ g '' D := by
    intro r hr
    have hr₀ : r ≠ 0 := hr.2
    have h₁ : f r + 1 = r⁻¹ := by simp [f]
    refine ⟨f r, ⟨hr.1, ?_⟩, ?_⟩
    · intro hf₁
      exact inv_ne_zero hr₀ (by rw [← h₁, mem_singleton_iff.mp hf₁]; norm_num)
    · simp [g,h₁]
  have hnull := measure_mono_null hsubset (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hder hD)
  have hdiff := wholeResolventVectorMeasure_null_of_no_zero A hA a ha hell hs v
    ((hf hN).diff (measurableSet_singleton 0)) (by simp) hnull (fun r hr => hflat (f r) hr.1)
  apply measure_mono_null (t := S \ {0} ∪ {0})
  · intro r hr
    by_cases hz : r = 0
    · exact Or.inr hz
    · exact Or.inl ⟨hr,hz⟩
  · exact measure_union_null hdiff (wholeResolventVectorMeasure_zero A hA a ha hell hs v)

/-- Any singular spectral measure is supported on the countable set of
flat levels. The restriction away from those levels is absolutely continuous. -/
theorem physicalEnergySpectralMeasure_ac_off_flat :
    (physicalEnergySpectralMeasure A hA a ha hell hs v).restrict {E | ¬ Flat A E} ≪ (volume : Measure ℝ) := by
  have hF : {E | Flat A E}.Countable := (countable_weak_energies A hA hs a ha hell 0).mono (fun _ h => h 0)
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hn
  rw [Measure.restrict_apply hN]
  exact physicalEnergySpectralMeasure_null_off_flat A hA a ha hell hs v
    (hN.inter hF.measurableSet.compl) (measure_mono_null inter_subset_left hn) (fun _ h => h.2)

/-- In the absence of flat bands the physical scalar spectral measure of
every Euclidean L² vector is absolutely continuous. -/
theorem physicalEnergySpectralMeasure_ac_of_noFlat (hflat : NoFlatOn A univ) :
    physicalEnergySpectralMeasure A hA a ha hell hs v ≪ (volume : Measure ℝ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN hn
  exact physicalEnergySpectralMeasure_null_off_flat A hA a ha hell hs v hN hn
    (fun E _ => (noFlatOn_iff_not_flat A univ).mp hflat E (mem_univ _))

end PeriodicAcoustic
