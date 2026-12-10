import PeriodicAcoustic.BlochCoreGraph
import PeriodicAcoustic.WholeSpaceBloch

/-! The actual whole-space Bloch unitary intertwines momentum on smooth
compactly supported test functions. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter
open scoped ContDiff ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem blochCellProjection_measurePreserving :
    MeasurePreserving (fun y : BlochCellPoint => torusProjection y.1) blochCellMeasure volume := by
  have hm : Measurable (fun y : BlochCellPoint => torusProjection y.1) :=
    torusProjection_quotient.continuous.measurable.comp measurable_subtype_coe
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hm]
  calc
    _ = ∫⁻ x in halfOpenUnitCube, f (torusProjection x) :=
      lintegral_subtype_comap measurableSet_halfOpenUnitCube (f ∘ torusProjection)
    _ = _ := by
      symm
      change (∫⁻ x : Cell, f x) = ∫⁻ y in {x : Phase | ∀ i, x i ∈ Set.Ioc 0 1},
        f (fun i => (y i : UnitAddCircle))
      convert! UnitAddTorus.lintegral_preimage f (0 : Phase) using 1
      simp only [Pi.zero_apply, zero_add]

def periodicCellRestriction : CellL2 →ₗᵢ[ℂ] FundamentalCellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun y : BlochCellPoint => torusProjection y.1) blochCellProjection_measurePreserving

theorem periodicCellRestriction_ae (u : CellL2) :
    ∀ᵐ y ∂blochCellMeasure, periodicCellRestriction u y = u (torusProjection y.1) :=
  Lp.coeFn_compMeasurePreserving u blochCellProjection_measurePreserving

def wholeSpaceMomentumValue (j : Fin 3) (u : Phase → ℂ) (y : Phase) : ℂ :=
  -Complex.I * fderiv ℝ u y (coordinateUnit j)

theorem wholeSpaceMomentumValue_hasCompactSupport {u : Phase → ℂ} (hs : HasCompactSupport u) (j : Fin 3) :
    HasCompactSupport (wholeSpaceMomentumValue j u) := (hs.fderiv_apply ℝ (coordinateUnit j)).mul_left

theorem wholeSpaceMomentumValue_continuous {u : Phase → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin 3) :
    Continuous (wholeSpaceMomentumValue j u) :=
  continuous_const.mul ((contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const).continuous

theorem wholeSpaceMomentumValue_memLp {u : Phase → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (j : Fin 3) : MemLp (wholeSpaceMomentumValue j u) 2 (volume : Measure Phase) :=
  (wholeSpaceMomentumValue_continuous hu j).memLp_of_hasCompactSupport (wholeSpaceMomentumValue_hasCompactSupport hs j)

def wholeSpaceCore (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) : WholeSpaceL2 :=
  (hu.continuous.memLp_of_hasCompactSupport hs).toLp u

def wholeSpaceCoreMomentum (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (j : Fin 3) : WholeSpaceL2 :=
  (wholeSpaceMomentumValue_memLp hu hs j).toLp (wholeSpaceMomentumValue j u)

/-- On the smooth compactly supported core, transformation by the actual
unitary produces the physical weak Bloch value and all shifted momenta. -/
theorem wholeSpaceBlochCore_graph (u : Phase → ℂ) (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ∀ᵐ q : Cell ∂volume, ∃ w : formGraph (blochPhaseLift q),
      wholeSpaceBlochEquiv (wholeSpaceCore u hu hs) q = periodicCellRestriction (formGraphValue _ w) ∧
      ∀ j, wholeSpaceBlochEquiv (wholeSpaceCoreMomentum u hu hs j) q =
        periodicCellRestriction (formGraphGrad _ j w) := by
  have h := wholeSpaceBlochEquiv_compact_ae u (hu.continuous.memLp_of_hasCompactSupport hs) hs
  have hd (j : Fin 3) := wholeSpaceBlochEquiv_compact_ae (wholeSpaceMomentumValue j u)
    (wholeSpaceMomentumValue_memLp hu hs j) (wholeSpaceMomentumValue_hasCompactSupport hs j)
  filter_upwards [h, ae_all_iff.mpr hd] with q hq hdq
  obtain ⟨w, hw, hg⟩ := blochCellWave_exists_graph hu hs (blochPhaseLift q)
  have hpres := blochCellProjection_measurePreserving.quasiMeasurePreserving
  refine ⟨w, ?_, fun j => ?_⟩
  · apply Lp.ext
    filter_upwards [hq, periodicCellRestriction_ae (formGraphValue _ w), hpres.ae hw] with y h₁ h₂ h₃
    exact h₁.trans ((blochCellWave_projection u (blochPhaseLift q) y.1).symm.trans (h₃.symm.trans h₂.symm))
  · apply Lp.ext
    filter_upwards [hdq j, periodicCellRestriction_ae (formGraphGrad _ j w), hpres.ae (hg j)]
      with y h₁ h₂ h₃
    exact h₁.trans ((blochCellWave_projection (wholeSpaceMomentumValue j u)
      (blochPhaseLift q) y.1).symm.trans (h₃.symm.trans h₂.symm))

end PeriodicAcoustic
