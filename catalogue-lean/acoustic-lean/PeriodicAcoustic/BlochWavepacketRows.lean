import PeriodicAcoustic.BlochWavepacket

/-! Evaluation of Bochner inverse-Fourier rows by passing first to
continuous functions on the closed spatial cube. -/

noncomputable section
open MeasureTheory Filter Set UnitAddTorus
namespace PeriodicAcoustic
attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private abbrev SpatialBox := Fin 3 → Icc (0 : ℝ) 1

private def cellBoxInclusion (x : BlochCellPoint) (j : Fin 3) : Icc (0 : ℝ) 1 :=
  ⟨x.1 j,(x.2 j).1.le,(x.2 j).2⟩

private theorem cellBoxInclusion_measurable : Measurable cellBoxInclusion :=
  measurable_pi_lambda _ fun j => ((measurable_pi_apply j).comp measurable_subtype_coe).subtype_mk

private def spatialBoxRestrict : C(SpatialBox,ℂ) →L[ℂ] FundamentalCellL2 :=
  let μ : Measure SpatialBox := blochCellMeasure.map cellBoxInclusion
  let hr : MeasurePreserving cellBoxInclusion blochCellMeasure μ := ⟨cellBoxInclusion_measurable,rfl⟩
  (Lp.compMeasurePreservingₗᵢ ℂ cellBoxInclusion hr).toContinuousLinearMap.comp (ContinuousMap.toLp 2 μ ℂ)

private theorem spatialBoxRestrict_ae (f : C(SpatialBox,ℂ)) :
    (spatialBoxRestrict f : BlochCellPoint → ℂ) =ᵐ[blochCellMeasure] fun y => f (cellBoxInclusion y) := by
  let μ : Measure SpatialBox := blochCellMeasure.map cellBoxInclusion
  let hr : MeasurePreserving cellBoxInclusion blochCellMeasure μ := ⟨cellBoxInclusion_measurable,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 μ ℂ f) hr).trans
    (hr.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p := 2) μ f))

private def spatialKernel (n m : Index) : C(Phase,C(SpatialBox,ℂ)) :=
  ContinuousMap.curry (⟨fun z => blochGaugeValue (-momentum z.1 n) (latticeEmbedding m + (fun j => (z.2 j).1)),
    by
      have h₁ : Continuous (fun z : Phase × SpatialBox => -momentum z.1 n) := by
        apply continuous_pi
        intro i
        change Continuous (fun z : Phase × SpatialBox => -((2*Real.pi)*(n i : ℝ)+z.1 i))
        fun_prop
      have h₂ : Continuous (fun z : Phase × SpatialBox => latticeEmbedding m + fun j => (z.2 j).1) := by
        apply continuous_pi
        intro i
        change Continuous (fun z : Phase × SpatialBox => (m i : ℝ) + (z.2 i).1)
        fun_prop
      exact blochGaugeValue_continuous.comp (h₁.prodMk h₂)⟩ : C(Phase × SpatialBox,ℂ))

private def spatialField (n m : Index) (g : CellL2) (q : Cell) : C(SpatialBox,ℂ) :=
  g q • spatialKernel n m (blochPhaseLift q)

private theorem spatialField_integrable (n m : Index) (g : CellL2) : Integrable (spatialField n m g) := by
  apply ((Lp.memLp g).integrable (by norm_num)).norm.mono'
  · exact (Lp.aestronglyMeasurable g).smul <|
      (spatialKernel n m).continuous.comp_aestronglyMeasurable blochPhaseLift_measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun q => by
      change ‖g q • spatialKernel n m (blochPhaseLift q)‖ ≤ _
      rw [norm_smul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro x
      exact (blochGaugeValue_norm _ _).le

/-- Row evaluation for an arbitrary phase field whose character-weighted
representatives have the stated wavepacket profile. -/
theorem inverseRow_wavepacket_ae (W : BlochFieldL2) (g : CellL2) (n m : Index)
    (h : ∀ᵐ q : Cell ∂volume, ∀ᵐ y ∂blochCellMeasure, mFourier m q * W q y =
      g q * blochGauge (-momentum (blochPhaseLift q) n) (latticeEmbedding m + y.1)) :
    (fun y : BlochCellPoint => (vectorFourierEquiv FundamentalCellL2).symm W m y)
      =ᵐ[blochCellMeasure] fun y => inverseBlochWavepacket n g (latticeEmbedding m+y.1) := by
  have hs := spatialField_integrable n m g
  have hrows : (fun q : Cell => mFourier m q • W q) =ᵐ[volume] fun q => spatialBoxRestrict (spatialField n m g q) := by
    filter_upwards [h] with q hq
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (mFourier m q) (W q),spatialBoxRestrict_ae (spatialField n m g q),hq]
      with y h1 h2 h3
    rw [h1,h2]
    change mFourier m q * W q y = g q * blochGaugeValue _ _
    rw [blochGaugeValue_eq]
    exact h3
  have he : (vectorFourierEquiv FundamentalCellL2).symm W m =
      spatialBoxRestrict (∫ q, spatialField n m g q) := by
    rw [vectorFourierEquiv_inverse]
    simp only [mFourierCoeff,neg_neg]
    exact (integral_congr_ae hrows).trans (spatialBoxRestrict.integral_comp_comm hs)
  rw [he]
  filter_upwards [spatialBoxRestrict_ae (∫ q, spatialField n m g q)] with y hy
  rw [hy, ContinuousMap.integral_apply hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => by
    change g q * blochGaugeValue _ _ = blochGauge _ _ * g q
    rw [blochGaugeValue_eq,mul_comm]
    rfl

/-- Equality on almost every point of every cell reconstructs equality almost
everywhere on the whole Euclidean space. -/
theorem ae_wholeSpace_of_ae_cells (u : WholeSpaceL2) (f : Phase → ℂ) (hf : Measurable f)
    (h : ∀ n, ∀ᵐ y ∂blochCellMeasure, u (latticeEmbedding n + y.1) = f (latticeEmbedding n + y.1)) :
    (u : Phase → ℂ) =ᵐ[volume] f := by
  have hp : ∀ᵐ z ∂LatticeCellMeasure, u (blochCellEquiv z) = f (blochCellEquiv z) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((Lp.stronglyMeasurable u).measurable.comp blochCellEquiv.measurable)
      (hf.comp blochCellEquiv.measurable))).mpr (Eventually.of_forall h)
  change ∀ᵐ y ∂(volume : Measure Phase), u y = f y
  simpa only [MeasurableEquiv.apply_symm_apply] using
    blochCellEquiv_symm_measurePreserving.quasiMeasurePreserving.ae hp

end PeriodicAcoustic
