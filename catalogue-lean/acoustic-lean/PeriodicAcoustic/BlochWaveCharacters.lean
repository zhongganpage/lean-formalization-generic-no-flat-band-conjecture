import PeriodicAcoustic.BlochMultipliers

/-! Character cancellation for inverse Bloch wavepackets. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem gauge_add_phase (k l y : Phase) :
    blochGauge (k+l) y = blochGauge k y * blochGauge l y := by
  unfold blochGauge blochDot
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,Complex.ofReal_add,mul_add,Complex.exp_add]

private theorem gauge_neg_swap (k y : Phase) : blochGauge (-k) y = blochGauge k (-y) := by
  unfold blochGauge blochDot
  simp only [Pi.neg_apply,neg_mul,mul_neg]

private theorem gauge_discrete_phase (n : Index) (y : Phase) :
    blochGauge (-physicalPhase (latticeEmbedding n)) y = mFourier n (torusProjection y) := by
  have he : -Complex.I * ((blochDot (-physicalPhase (latticeEmbedding n)) y) : ℂ) =
      ∑ j, (-Complex.I) * (((-(2*Real.pi*(n j:ℝ)) : ℝ):ℂ) * (y j : ℂ)) := by
    simp only [blochDot,Pi.neg_apply,physicalPhase,latticeEmbedding,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
      Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  rw [blochGauge,he,Complex.exp_sum]
  simp only [mFourier,torusProjection,ContinuousMap.coe_mk,fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  ring

theorem blochGauge_neg_momentum (k : Phase) (n : Index) (y : Phase) :
    blochGauge (-momentum k n) y = blochGauge (-k) y * mFourier n (torusProjection y) := by
  have h : -momentum k n = -k + -physicalPhase (latticeEmbedding n) := by
    funext j
    change -(2*Real.pi*(n j:ℝ)+k j) = -(k j) + -(2*Real.pi*(n j:ℝ))
    ring
  rw [h,gauge_add_phase,gauge_discrete_phase]

/-- The lattice character and the within-cell character combine into the
positive physical momentum plane wave after multiplying by the periodic gauge. -/
theorem blochGauge_momentum_lattice (q : Cell) (n m : Index) (y : Phase) :
    blochGauge (blochPhaseLift q) y *
      blochGauge (-momentum (blochPhaseLift q) n) (latticeEmbedding m + y) =
        mFourier m q * mFourier n (torusProjection y) := by
  have hm : blochGauge (-blochPhaseLift q) (latticeEmbedding m) = mFourier m q := by
    rw [gauge_neg_swap, ← latticeEmbedding.map_neg, blochGauge_lattice, neg_neg]
  have hcan : blochGauge (-blochPhaseLift q) y * blochGauge (blochPhaseLift q) y = 1 := by
    simpa only [blochGaugeValue_eq] using blochGaugeValue_neg_mul (blochPhaseLift q) y
  rw [blochGauge_neg_momentum, torusProjection_lattice_add, blochGauge_add_spatial, hm]
  linear_combination (mFourier m q * mFourier n (torusProjection y)) * hcan

/-- The representative of an ungauged one-mode packet, multiplied by the
positive character used in the Bochner inverse lattice Fourier coefficient. -/
theorem ungaugedModePacket_row_ae (g : CellL2) (n m : Index) :
    let W := blochFieldGaugeEquiv.symm (blochScalarLift FundamentalCellL2 (periodicCellRestriction (mFourierBasis n)) g)
    ∀ᵐ q : Cell ∂volume, ∀ᵐ y ∂blochCellMeasure,
      mFourier m q * W q y = g q * blochGauge (-momentum (blochPhaseLift q) n) (latticeEmbedding m + y.1) := by
  let v := periodicCellRestriction (mFourierBasis n)
  let T := blochScalarLift FundamentalCellL2 v g
  let W := blochFieldGaugeEquiv.symm T
  have hmode : ∀ᵐ y ∂blochCellMeasure, v y = mFourier n (torusProjection y.1) := by
    filter_upwards [periodicCellRestriction_ae (mFourierBasis n),
      blochCellProjection_measurePreserving.quasiMeasurePreserving.ae (coeFn_mFourierLp (d := Fin 3) 2 n)] with y ha hb
    exact ha.trans (by simpa only [coe_mFourierBasis] using hb)
  have hWT := blochFieldGaugeEquiv_ae W
  change (blochFieldGaugeEquiv (blochFieldGaugeEquiv.symm T) : Cell → FundamentalCellL2) =ᵐ[volume] _ at hWT
  rw [LinearIsometryEquiv.apply_symm_apply] at hWT
  filter_upwards [hWT,blochScalarLift_ae FundamentalCellL2 v g] with q hw hT
  have ht : T q = (g q) • v := hT
  have hp := blochFibreGauge_ae (blochPhaseLift q) (W q)
  rw [← hw, ht] at hp
  filter_upwards [hp, Lp.coeFn_smul (g q) v, hmode] with y hy hs hv
  rw [hs, Pi.smul_apply, smul_eq_mul, hv, blochGaugeValue_eq] at hy
  change mFourier m q * W q y = g q * _
  apply mul_left_cancel₀ (show blochGauge (blochPhaseLift q) y.1 ≠ 0 from Complex.exp_ne_zero _)
  calc
    _ = mFourier m q * (blochGauge (blochPhaseLift q) y.1 * W q y) := by ring
    _ = g q * (mFourier m q * mFourier n (torusProjection y.1)) := by rw [← hy]; ring
    _ = _ := by rw [← blochGauge_momentum_lattice q n m y.1]; ring

end PeriodicAcoustic
