import PeriodicAcoustic.Class69MassChartDisplacements

/-! Normalization of the triangular primitives is exactly Haar mass on
the marked unit cell. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff ENNReal

namespace PeriodicAcoustic.Class69

attribute [local instance] circleHaarMeasureSpace

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def cellLiftDensity (ρ : Cell → ℝ) (t x y : ℝ) : ℝ :=
  ρ ![(t : UnitAddCircle),(x : UnitAddCircle),(y : UnitAddCircle)]

private theorem unitCircle_integral_interval (f : UnitAddCircle → ℝ) :
    (∫ r in (0:ℝ)..1, f (r : UnitAddCircle)) = ∫ u : UnitAddCircle, f u := by
  change (∫ r in (0:ℝ)..1, f (r : UnitAddCircle)) =
    ∫ u, f u ∂AddCircle.haarAddCircle
  have h := AddCircle.intervalIntegral_preimage (1:ℝ) 0 f
  simpa only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] using h

theorem cellLiftDensity_axialMass_integral (ρ : Cell → ℝ) (hρ : Continuous ρ) :
    (∫ t in (0:ℝ)..1, axialMass (cellLiftDensity ρ) t) = ∫ x, ρ x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => UnitAddCircle) 0
  let e' := (MeasurableEquiv.refl UnitAddCircle).prodCongr
    (MeasurableEquiv.finTwoArrow : (Fin 2 → UnitAddCircle) ≃ᵐ UnitAddCircle × UnitAddCircle)
  have he : MeasurePreserving e := volume_preserving_piFinSuccAbove _ 0
  have he' : MeasurePreserving e' := (MeasurePreserving.id _).prod
    (volume_preserving_finTwoArrow UnitAddCircle)
  let E := e.trans e'
  have hE : MeasurePreserving E := he'.comp he
  let f (p : UnitAddCircle × UnitAddCircle × UnitAddCircle) :=
    ρ ![p.1,p.2.1,p.2.2]
  have hf : Continuous f := by
    apply hρ.comp
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  have hfEq : ρ ∘ E.symm = f := by
    funext p
    apply congrArg ρ
    funext i
    fin_cases i <;> rfl
  have hμ := (hE.symm E).integral_comp E.symm.measurableEmbedding ρ
  change (∫ p, (ρ ∘ E.symm) p) = ∫ x, ρ x at hμ
  rw [hfEq] at hμ
  rw [← hμ,Measure.volume_eq_prod,integral_prod f
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))]
  have hInner (t : UnitAddCircle) : Integrable (fun p : UnitAddCircle × UnitAddCircle => f (t,p)) :=
    (hf.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [Measure.volume_eq_prod,integral_prod _ (hInner _)]
  simp only [axialMass,verticalMass,cellLiftDensity]
  simp_rw [← unitCircle_integral_interval]
  rfl

private theorem unitCircle_coe_add_one (a : ℝ) : ((a+1 : ℝ) : UnitAddCircle) = (a:UnitAddCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem cellLiftDensity_periodic_time (ρ : Cell → ℝ) (x y : ℝ) :
    Function.Periodic (fun t => cellLiftDensity ρ t x y) 1 := by
  intro t
  simp only [cellLiftDensity,unitCircle_coe_add_one]

theorem cellLiftDensity_periodic_horizontal (ρ : Cell → ℝ) (t y : ℝ) :
    Function.Periodic (fun x => cellLiftDensity ρ t x y) 1 := by
  intro x
  simp only [cellLiftDensity,unitCircle_coe_add_one]

theorem cellLiftDensity_periodic_vertical (ρ : Cell → ℝ) (t x : ℝ) :
    Function.Periodic (cellLiftDensity ρ t x) 1 := by
  intro y
  simp only [cellLiftDensity,unitCircle_coe_add_one]

theorem cellLiftDensity_contDiff (ρ : Cell → ℝ)
    (hρ : ContDiff ℝ ∞ (ρ ∘ torusProjection)) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => cellLiftDensity ρ p.1.1 p.1.2 p.2) := by
  let g (p : (ℝ × ℝ) × ℝ) : Phase := ![p.1.1,p.1.2,p.2]
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  have he : (ρ ∘ torusProjection) ∘ g =
      (fun p : (ℝ × ℝ) × ℝ => cellLiftDensity ρ p.1.1 p.1.2 p.2) := by
    funext p
    apply congrArg ρ
    funext j
    fin_cases j <;> rfl
  rw [← he]
  exact hρ.comp hg

/-- The literal chart for any positive, smooth, Haar-normalized cell
density, using the source's successive conditional primitives. -/
def cellTriangularMassChart (ρ : Cell → ℝ)
    (hρ : ContDiff ℝ ∞ (ρ ∘ torusProjection)) (hpos : ∀ x, 0 < ρ x)
    (hnormal : (∫ x, ρ x) = 1) : TriangularMassChart (cellLiftDensity ρ) :=
  triangularMassChartOfSmooth (cellLiftDensity ρ) (cellLiftDensity_contDiff ρ hρ)
    (fun _ _ _ => hpos _) (cellLiftDensity_periodic_time ρ)
    (cellLiftDensity_periodic_horizontal ρ) (cellLiftDensity_periodic_vertical ρ)
    ((cellLiftDensity_axialMass_integral ρ
      (torusProjection_quotient.continuous_iff.mpr hρ.continuous)).trans hnormal)

theorem cellTriangularMassChart_exists_displacements (ρ : Cell → ℝ)
    (hρ : ContDiff ℝ ∞ (ρ ∘ torusProjection)) (hpos : ∀ x, 0 < ρ x)
    (hnormal : (∫ x, ρ x) = 1) :
    Nonempty (MassChartDisplacements ρ (cellTriangularMassChart ρ hρ hpos hnormal).coordinateMap) := by
  apply (cellTriangularMassChart ρ hρ hpos hnormal).exists_massChartDisplacements ρ
  · intro p
    congr 1
    funext i
    fin_cases i <;> rfl
  · exact cellLiftDensity_contDiff ρ hρ
  · exact fun _ _ _ => hpos _
  · intro t x y n
    simpa only [mul_one] using ((cellLiftDensity_periodic_time ρ x y).int_mul n) t
  · intro t x y n
    simpa only [mul_one] using ((cellLiftDensity_periodic_horizontal ρ t y).int_mul n) x

end PeriodicAcoustic.Class69

