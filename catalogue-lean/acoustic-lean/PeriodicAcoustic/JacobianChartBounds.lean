import PeriodicAcoustic.BoundedChartPullback
import PeriodicAcoustic.DisplacementCharacters

/-! A Jacobian substitution with a positive lower bound gives the volume
domination and bounded L² coordinate maps used in the Sobolev chart proof. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem BoundedChartMap.of_integral_substitution (F : Cell → Cell) (hf : Measurable F) (J : Cell → ℝ)
    (hJ : Integrable J (volume : Measure Cell)) (c : ℝ) (hc : 0 < c)
    (hfloor : ∀ᵐ x ∂(volume : Measure Cell), c ≤ J x)
    (hsub : ∀ g : Cell → ℂ, (∫ y, g y) = ∫ x, (J x : ℂ) * g (F x)) : BoundedChartMap F := by
  refine ⟨hf, ENNReal.ofReal c⁻¹, ENNReal.ofReal_ne_top, Measure.le_iff.mpr (fun s hs => ?_)⟩
  let t := F ⁻¹' s
  have ht : MeasurableSet t := hf hs
  have h := hsub (s.indicator (fun _ => (1 : ℂ)))
  have hind (x : Cell) :
      (J x : ℂ) * s.indicator (fun _ => (1 : ℂ)) (F x) = t.indicator (fun z => (J z : ℂ)) x := by
    by_cases hx : F x ∈ s
    · simp only [Set.indicator_of_mem hx, mul_one, Set.indicator_of_mem (show x ∈ t from hx)]
    · simp only [Set.indicator_of_notMem hx, mul_zero, Set.indicator_of_notMem (show x ∉ t from hx)]
  simp only [hind, integral_indicator hs, integral_indicator ht, setIntegral_const,
    Complex.real_smul, mul_one, integral_complex_ofReal] at h
  have hvol : (volume : Measure Cell).real s = ∫ x in t, J x := Complex.ofReal_injective h
  have hle : (volume : Measure Cell).real t * c ≤ (volume : Measure Cell).real s := by
    rw [hvol, ← smul_eq_mul, ← setIntegral_const]
    exact integral_mono_ae (integrable_const _) hJ.integrableOn (ae_restrict_of_ae hfloor)
  rw [Measure.map_apply hf hs, Measure.smul_apply, smul_eq_mul]
  change volume t ≤ ENNReal.ofReal c⁻¹ * volume s
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le), ← div_eq_inv_mul]
  exact (le_div_iff₀ hc).mpr hle

theorem ConductivityChange.boundedChartMap {F : Cell → Cell} {D A C : Field} {J ρ : Cell → ℝ}
    (h : ConductivityChange F D A C J ρ) (hf : Measurable F) (hJ : Integrable J (volume : Measure Cell))
    (c : ℝ) (hc : 0 < c) (hcJ : ∀ᵐ x ∂(volume : Measure Cell), c ≤ J x) : BoundedChartMap F :=
  BoundedChartMap.of_integral_substitution F hf J hJ c hc hcJ h.integrate

private def gaugeCM (k : Phase) (χ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ))) : C(Cell,ℂ) :=
  ⟨displacementPhase k χ, Complex.continuous_exp.comp (continuous_finsetSum _ (fun i _ =>
    (continuous_const.mul (hχ i).continuous).mul continuous_const))⟩

private theorem inverse_gauge (k : Phase) (χ ψ : Fin 3 → Cell → ℝ) (x y : Cell)
    (h : ∀ i, ψ i y = - χ i x) : displacementPhase k χ x * displacementPhase k ψ y = 1 := by
  simp only [displacementPhase, ← Complex.exp_add, h, Complex.ofReal_neg, mul_neg, neg_mul,
    Finset.sum_neg_distrib, add_neg_cancel, Complex.exp_zero]

/-- For inverse smooth equivariant lifts with bounded transported volumes,
all the L² and graph pullback operators are constructed internally. -/
theorem exists_fibreCoordinatePullback_of_bounded_displacements (k : Phase) (χ ψ : Fin 3 → Cell → ℝ)
    (hχ : ∀ i, SmoothPeriodicScalar (fun x => (χ i x : ℂ)))
    (hψ : ∀ i, SmoothPeriodicScalar (fun x => (ψ i x : ℂ)))
    (D R : Field) (hD : BoundedField D) (hR : BoundedField R)
    (dχ : ∀ x i p, (D x i p : ℂ) = (if i = p then 1 else 0) +
      coordinateDeriv p (fun y => (χ i y : ℂ)) x)
    (dψ : ∀ x i p, (R x i p : ℂ) = (if i = p then 1 else 0) +
      coordinateDeriv p (fun y => (ψ i y : ℂ)) x)
    (hF : BoundedChartMap (displacementMap χ)) (hG : BoundedChartMap (displacementMap ψ))
    (hGF : Function.LeftInverse (displacementMap ψ) (displacementMap χ))
    (hFG : Function.RightInverse (displacementMap ψ) (displacementMap χ))
    (hlift : ∀ x i, ψ i (displacementMap χ x) = -χ i x) :
    Nonempty (FibreCoordinatePullback (displacementMap χ) D k k) := by
  have hi (y : Cell) (i : Fin 3) : χ i (displacementMap ψ y) = -ψ i y := by
    have he := hlift (displacementMap ψ y) i
    rw [hFG] at he
    linarith
  obtain ⟨T,hT,hI⟩ := exists_phasePullbackEquiv hF hG hGF hFG (gaugeCM k χ hχ) (gaugeCM k ψ hψ)
    (fun x => inverse_gauge k χ ψ _ _ (hlift x)) (fun y => inverse_gauge k ψ χ _ _ (hi y))
  exact exists_fibreCoordinatePullback_of_displacements k χ ψ hχ hψ D R hD hR dχ dψ T
    hF.quasiMeasurePreserving hG.quasiMeasurePreserving hT hI

end PeriodicAcoustic
