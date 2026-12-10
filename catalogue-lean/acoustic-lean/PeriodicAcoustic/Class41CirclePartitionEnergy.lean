import PeriodicAcoustic.Class41CirclePiecewiseMomentum
import PeriodicAcoustic.Class41CircleIntervalPullback

/-! Exact quadratic-form decomposition on the real cells of a marked
circle partition. The normalized Haar convention contributes no
additional density at period one. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal Interval InnerProductSpace

namespace PeriodicAcoustic.Class41

local instance circleOnePosPartition : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem circleFourier_norm_sq_eq_integral (u : CircleFourierL2) :
    ‖u‖^2 = ∫ z : AddCircle (1 : ℝ), ‖u z‖^2 ∂(@AddCircle.haarAddCircle 1 circleOnePosPartition) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner u u)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => (norm_sq_eq_re_inner (𝕜 := ℂ) (u z)).symm

/-- Splitting the real period into any ordered partition preserves the
actual kinetic and bounded-potential quadratic forms. -/
theorem circleFourier_partition_energy (f g : CircleFourierL2) (κ : ℝ)
    (W : AddCircle (1 : ℝ) → ℝ) (hW : Measurable W) {B : ℝ} (hB : ∀ z, ‖W z‖ ≤ B)
    (x : ℕ → ℝ) (N : ℕ) (hEnd : x N = x 0+1)
    (hOrder : ∀ j < N, x j ≤ x (j+1))
    (hRange : ∀ j < N, 0 ≤ x j ∧ x (j+1) ≤ 1) :
    (∑ j ∈ Finset.range N, ∫ t in x j..x (j+1),
      κ*‖g (t : AddCircle (1 : ℝ))‖^2+W (t : AddCircle (1 : ℝ))*‖f (t : AddCircle (1 : ℝ))‖^2) =
      κ*‖g‖^2 + ∫ z, W z*‖f z‖^2 ∂(@AddCircle.haarAddCircle 1 circleOnePosPartition) := by
  let Q (z : AddCircle (1 : ℝ)) := κ*‖g z‖^2+W z*‖f z‖^2
  have hW' : Measurable (fun t : ℝ => W (t : AddCircle (1 : ℝ))) :=
    hW.comp (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hI (j : ℕ) (hj : j < N) : IntervalIntegrable
      (fun t : ℝ => Q (t : AddCircle (1 : ℝ))) volume (x j) (x (j+1)) := by
    obtain ⟨hl,hr⟩ := hRange j hj
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hOrder j hj)).mpr
    have hg := (circleFourier_restrict_memLp g hl hr).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hf := (circleFourier_restrict_memLp f hl hr).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    exact (hg.const_mul κ).add (hf.bdd_mul hW'.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hB _))
  have hg := (Lp.memLp g).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hf := (Lp.memLp f).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  rw [show (∑ j ∈ Finset.range N, ∫ t in x j..x (j+1),
      κ*‖g (t : AddCircle (1 : ℝ))‖^2+W (t : AddCircle (1 : ℝ))*‖f (t : AddCircle (1 : ℝ))‖^2) =
      (1 : ℝ) • ∫ z, Q z ∂(@AddCircle.haarAddCircle 1 circleOnePosPartition) from
    circlePartition_integral Q x N hEnd hI,one_smul]
  dsimp only [Q]
  rw [integral_add (hg.const_mul κ) (hf.bdd_mul hW.aestronglyMeasurable <| Filter.Eventually.of_forall hB),
    integral_const_mul,← circleFourier_norm_sq_eq_integral]

end PeriodicAcoustic.Class41
