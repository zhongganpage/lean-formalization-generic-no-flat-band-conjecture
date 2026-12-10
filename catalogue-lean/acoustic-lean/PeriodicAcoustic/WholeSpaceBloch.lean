import PeriodicAcoustic.BlochGaugeUnitary
import PeriodicAcoustic.BlochGaugeDerivative
import PeriodicAcoustic.VectorBlochFourier

/-! The complex unitary on physical L² and its finite lattice-sum formula. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem blochGaugeValue_eq (k y : Phase) : blochGaugeValue k y = blochGauge k y := by
  simp [blochGaugeValue, blochGauge, blochDot]

private theorem blochGauge_lattice_character (t : Phase) (n : Index) :
    blochGauge (physicalPhase t) (latticeEmbedding n) = mFourier (-n) (torusProjection t) := by
  have he : -Complex.I * ((blochDot (physicalPhase t) (latticeEmbedding n)) : ℂ) =
      ∑ j, (-Complex.I) * (((2 * Real.pi * t j : ℝ) : ℂ) * (n j : ℂ)) := by
    simp only [blochDot, physicalPhase, latticeEmbedding, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum]
  rw [blochGauge, he, Complex.exp_sum]
  simp only [mFourier, torusProjection, ContinuousMap.coe_mk, fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg]
  push_cast
  ring

/-- The discrete Fourier character uses the negative exponent corresponding
to the physical angular phase and to the periodic gauge. -/
theorem blochGauge_lattice (q : Cell) (n : Index) :
    blochGauge (blochPhaseLift q) (latticeEmbedding n) = mFourier (-n) q := by
  let t := (measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ)) q).1
  have ht : torusProjection t = q := (measurableEquivPiIoc (fun _ : Fin 3 => -(1/2 : ℝ))).symm_apply_apply q
  exact (blochGauge_lattice_character t n).trans (congrArg (mFourier (-n)) ht)

theorem blochGauge_add_spatial (k x y : Phase) : blochGauge k (x+y) = blochGauge k x * blochGauge k y := by
  simp only [blochGauge, blochDot, Pi.add_apply, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

/-- The spatial cell unitary, vector-valued lattice Fourier transform, and
periodic Bloch gauge, in this order. -/
def wholeSpaceBlochEquiv : WholeSpaceL2 ≃ₗᵢ[ℂ] BlochFieldL2 :=
  (wholeSpaceCellSequenceEquiv.trans (vectorFourierEquiv FundamentalCellL2)).trans blochFieldGaugeEquiv

/-- If just the lattice cells in S carry mass, the actual whole-space L²
unitary agrees with the finite gauged periodization almost everywhere. -/
theorem wholeSpaceBlochEquiv_finite_ae (u : WholeSpaceL2) (S : Finset Index)
    (hS : ∀ n ∉ S, wholeSpaceCellSequenceEquiv u n = 0) :
    ∀ᵐ q : Cell ∂volume, ∀ᵐ y ∂blochCellMeasure,
      wholeSpaceBlochEquiv u q y = blochGaugedFinite S u (blochPhaseLift q) y.1 := by
  let v := vectorFourierEquiv FundamentalCellL2 (wholeSpaceCellSequenceEquiv u)
  filter_upwards [blochFieldGaugeEquiv_ae v, vectorFourierEquiv_finite_slice blochCellMeasure
    (wholeSpaceCellSequenceEquiv u) S hS] with q hq hv
  change ∀ᵐ y ∂blochCellMeasure, blochFieldGaugeEquiv v q y = _
  rw [hq]
  filter_upwards [blochFibreGauge_ae (blochPhaseLift q) (v q),hv,
    ae_all_iff.mpr (fun n => wholeSpaceCellSequenceEquiv_ae u n)] with y hy hu htrans
  rw [hy]
  change blochGaugeValue (blochPhaseLift q) y.1 * vectorFourierEquiv FundamentalCellL2
    (wholeSpaceCellSequenceEquiv u) q y = _
  rw [hu, Finset.mul_sum, blochGaugedFinite]
  apply Finset.sum_congr rfl
  intro n _
  rw [htrans n, blochGaugeValue_eq, ← blochGauge_lattice, ← mul_assoc, ← blochGauge_add_spatial]
  simp only [blochWaveTerm, add_comm y.1]

/-- On every compactly supported L² input the unitary is the classical
gauged periodization of the specified input representative. -/
theorem wholeSpaceBlochEquiv_compact_ae (f : Phase → ℂ)
    (hf : MemLp f 2 (volume : Measure Phase)) (hs : HasCompactSupport f) :
    ∀ᵐ q : Cell ∂volume, ∀ᵐ y ∂blochCellMeasure,
      wholeSpaceBlochEquiv (hf.toLp f) q y = blochGaugedLift f (blochPhaseLift q) y.1 := by
  obtain ⟨N,hN⟩ := exists_cube_for_bloch_support f hs 0 2
  have hy (y : BlochCellPoint) : y.1 ∈ Metric.ball (0 : Phase) 2 := by
    rw [Metric.mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (b := (1 : ℝ)) _ (by norm_num)
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    simpa only [Real.norm_eq_abs, abs_of_nonneg (y.2 j).1.le] using (y.2 j).2
  have hz (n : Index) (hn : n ∉ modeCube N) (y : BlochCellPoint) :
      f (y.1 + latticeEmbedding n) = 0 :=
    image_eq_zero_of_notMem_tsupport (hN y.1 (hy y) n hn)
  have hrep (n : Index) := ae_translate_cell_of_ae hf.coeFn_toLp n
  have hS (n : Index) (hn : n ∉ modeCube N) : wholeSpaceCellSequenceEquiv (hf.toLp f) n = 0 := by
    apply Lp.ext
    filter_upwards [wholeSpaceCellSequenceEquiv_ae (hf.toLp f) n,hrep n,
      Lp.coeFn_zero ℂ 2 blochCellMeasure] with y hx hr hy0
    exact hx.trans (hr.trans ((add_comm (latticeEmbedding n) y.1 ▸ hz n hn y).trans hy0.symm))
  filter_upwards [wholeSpaceBlochEquiv_finite_ae (hf.toLp f) (modeCube N) hS] with q hq
  filter_upwards [hq, ae_all_iff.mpr hrep] with y h hs'
  rw [h, blochGaugedLift, tsum_eq_sum fun n (hn : n ∉ modeCube N) =>
    show blochWaveTerm f (blochPhaseLift q) y.1 n = 0 by simp [blochWaveTerm,hz n hn y]]
  apply Finset.sum_congr rfl
  intro n _
  have he : (hf.toLp f) (y.1+latticeEmbedding n) = f (y.1+latticeEmbedding n) := by
    simpa only [add_comm y.1] using hs' n
  simp only [blochWaveTerm, he]

end PeriodicAcoustic
