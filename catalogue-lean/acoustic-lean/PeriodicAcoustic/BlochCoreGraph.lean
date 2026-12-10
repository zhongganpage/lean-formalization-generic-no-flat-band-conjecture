import PeriodicAcoustic.BlochGaugeDerivative
import PeriodicAcoustic.ClassicalChartCharacters
import PeriodicAcoustic.MarkedCoordinates

/-! A smooth compactly supported real-space test function gives a periodic
vector in the weak Bloch form graph at every real phase. -/

noncomputable section

open MeasureTheory UnitAddTorus Filter Metric Set
open scoped ContDiff Topology

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem blochDot_contDiff (k : Phase) : ContDiff ℝ ∞ (blochDot k) := by
  unfold blochDot
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)

private theorem blochGauge_contDiff (k : Phase) : ContDiff ℝ ∞ (blochGauge k) := by
  unfold blochGauge
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (blochDot_contDiff k)))

private theorem blochGaugedFinite_contDiff (S : Finset Index) {u : Phase → ℂ}
    (hu : ContDiff ℝ ∞ u) (k : Phase) : ContDiff ℝ ∞ (blochGaugedFinite S u k) := by
  unfold blochGaugedFinite
  apply ContDiff.sum
  intro n _
  have htrans : ContDiff ℝ ∞ (fun y : Phase => y + latticeEmbedding n) := contDiff_id.add contDiff_const
  exact ((blochGauge_contDiff k).comp htrans).mul (hu.comp htrans)

theorem blochGaugedLift_contDiff {u : Phase → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (k : Phase) : ContDiff ℝ ∞ (blochGaugedLift u k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  obtain ⟨N, hN⟩ := exists_cube_for_bloch_support u hs y 1
  apply (blochGaugedFinite_contDiff (modeCube N) hu k).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds y (by norm_num : (0 : ℝ) < 1)] with x hx
  apply tsum_eq_sum
  intro n hn
  have hz : u (x + latticeEmbedding n) = 0 := by
    by_contra he
    exact hN x hx n hn (subset_tsupport u he)
  simp only [blochWaveTerm, hz, mul_zero]

private def torusRepresentative : Cell → Phase := Function.surjInv torusProjection_quotient.surjective

/-- The descended, gauged Bloch wave on the spatial torus. -/
def blochCellWave (u : Phase → ℂ) (k : Phase) (x : Cell) : ℂ :=
  blochGaugedLift u k (torusRepresentative x)

@[simp] theorem blochCellWave_projection (u : Phase → ℂ) (k y : Phase) :
    blochCellWave u k (torusProjection y) = blochGaugedLift u k y := by
  have h := Function.rightInverse_surjInv torusProjection_quotient.surjective (torusProjection y)
  obtain ⟨n, hn⟩ := integer_translate_of_equal_projection h
  rw [blochCellWave, ← show Function.surjInv torusProjection_quotient.surjective (torusProjection y) =
    torusRepresentative (torusProjection y) from rfl, hn, blochGaugedLift_lattice_periodic]

theorem blochCellWave_smooth {u : Phase → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (k : Phase) : SmoothPeriodicScalar (blochCellWave u k) := by
  have he : blochCellWave u k ∘ torusProjection = blochGaugedLift u k := funext (blochCellWave_projection u k)
  unfold SmoothPeriodicScalar
  rw [he]
  exact blochGaugedLift_contDiff hu hs k

theorem blochCellWave_shifted_deriv {u : Phase → ℂ} (hu : Differentiable ℝ u)
    (hs : HasCompactSupport u) (k : Phase) (j : Fin 3) (x : Cell) :
    -Complex.I * coordinateDeriv j (blochCellWave u k) x + (k j : ℂ) * blochCellWave u k x =
      blochCellWave (fun z => -Complex.I * fderiv ℝ u z (coordinateUnit j)) k x := by
  obtain ⟨y, rfl⟩ := torusProjection_quotient.surjective x
  simpa only [coordinateDeriv, ← torusProjection_translate, blochCellWave_projection] using
    (blochGaugedLift_shifted_deriv hu hs k y j)

theorem blochCellWave_exists_graph {u : Phase → ℂ} (hu : ContDiff ℝ ∞ u)
    (hs : HasCompactSupport u) (k : Phase) : ∃ w : formGraph k,
    (∀ᵐ x ∂(volume : Measure Cell), formGraphValue k w x = blochCellWave u k x) ∧
    ∀ j, ∀ᵐ x ∂(volume : Measure Cell), formGraphGrad k j w x =
      blochCellWave (fun z => -Complex.I * fderiv ℝ u z (coordinateUnit j)) k x := by
  have h := blochCellWave_smooth hu hs k
  let f : C(Cell, ℂ) := ⟨blochCellWave u k, h.continuous⟩
  let d (j : Fin 3) : C(Cell, ℂ) :=
    ⟨coordinateDeriv j (blochCellWave u k), (h.coordinateDerivative j).continuous⟩
  obtain ⟨w, hw, hg⟩ := exists_graph_of_classical_derivatives k f d
    (fun j x t => h.hasDerivAt_translate x j t)
  refine ⟨w, hw, fun j => ?_⟩
  filter_upwards [hg j] with x hx
  exact hx.trans (blochCellWave_shifted_deriv (contDiff_infty_iff_fderiv.mp hu).1 hs k j x)

end PeriodicAcoustic
