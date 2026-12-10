import PeriodicAcoustic.BlochCoreTransport
import PeriodicAcoustic.FieldMultiplier
import Mathlib.MeasureTheory.Function.Holder

/-! Intertwining of bounded periodic multipliers by the genuine Bloch unitary. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter
open scoped ContDiff ENNReal
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

theorem torusProjection_lattice_add (n : Index) (y : Phase) :
    torusProjection (latticeEmbedding n + y) = torusProjection y := by
  funext j
  change (((n j : ℝ) + y j : ℝ) : UnitAddCircle) = (y j : UnitAddCircle)
  rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n j,by simp⟩,zero_add]

theorem torusProjection_quasiMeasurePreserving :
    Measure.QuasiMeasurePreserving torusProjection (volume : Measure Phase) (volume : Measure Cell) := by
  let e := blochCellEquiv.symm
  have h₁ : Measure.QuasiMeasurePreserving (fun y : Phase => (e y).2) volume blochCellMeasure :=
    (Measure.quasiMeasurePreserving_snd (μ := Measure.count) (ν := blochCellMeasure)).comp
      blochCellEquiv_symm_measurePreserving.quasiMeasurePreserving
  have h₂ := blochCellProjection_measurePreserving.quasiMeasurePreserving.comp h₁
  have he : (fun z : BlochCellPoint => torusProjection z.1) ∘ (fun y : Phase => (e y).2) = torusProjection := by
    funext y
    obtain ⟨p,rfl⟩ := blochCellEquiv.surjective y
    change torusProjection ((blochCellEquiv.symm (blochCellEquiv p)).2.1) = torusProjection (blochCellEquiv p)
    rw [MeasurableEquiv.symm_apply_apply, blochCellEquiv_apply, torusProjection_lattice_add]
  exact he ▸ h₂

/-- Multiplication of an L² vector by a given essentially bounded symbol. -/
def boundedSymbolL2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (g : X → ℂ) (hg : MemLp g ⊤ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hg.toLp g)

theorem boundedSymbolL2_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (g : X → ℂ) (hg : MemLp g ⊤ μ) (u : Lp ℂ 2 μ) :
    (boundedSymbolL2 g hg u : X → ℂ) =ᵐ[μ] fun x => g x * u x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hg.toLp g) u, hg.coeFn_toLp]
    with x h h'
  exact h.trans (congrArg (fun c : ℂ => c*u x) h')

private theorem liftedEntry_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} (r : X → Cell)
    (hr : Measure.QuasiMeasurePreserving r μ (volume : Measure Cell))
    (A : Field) (hA : BoundedField A) (i j : Fin 3) :
    MemLp (fun x => (A (r x) i j : ℂ)) ⊤ μ := by
  obtain ⟨b,hb⟩ := hA.bound
  refine memLp_top_of_bound ((Complex.continuous_ofReal.comp_aestronglyMeasurable
    (hA.measurable i j)).comp_quasiMeasurePreserving hr) b ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hr.ae (hb i j)

def wholeSpaceFieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3) :
    WholeSpaceL2 →L[ℂ] WholeSpaceL2 :=
  boundedSymbolL2 _ (liftedEntry_memLp _ torusProjection_quasiMeasurePreserving A hA i j)

def fundamentalCellFieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3) :
    FundamentalCellL2 →L[ℂ] FundamentalCellL2 :=
  boundedSymbolL2 _ (liftedEntry_memLp _ blochCellProjection_measurePreserving.quasiMeasurePreserving A hA i j)

theorem wholeSpaceFieldEntry_ae (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : WholeSpaceL2) :
    (wholeSpaceFieldEntry A hA i j f : Phase → ℂ) =ᵐ[volume] fun x => (A (torusProjection x) i j : ℂ)*f x :=
  boundedSymbolL2_ae _ _ _

theorem fundamentalCellFieldEntry_ae (A : Field) (hA : BoundedField A) (i j : Fin 3) (u : FundamentalCellL2) :
    (fundamentalCellFieldEntry A hA i j u : BlochCellPoint → ℂ) =ᵐ[blochCellMeasure]
      fun x => (A (torusProjection x.1) i j : ℂ)*u x :=
  boundedSymbolL2_ae _ _ _

theorem wholeSpaceCellSequenceEquiv_fieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (f : WholeSpaceL2) (n : Index) :
    wholeSpaceCellSequenceEquiv (wholeSpaceFieldEntry A hA i j f) n =
      fundamentalCellFieldEntry A hA i j (wholeSpaceCellSequenceEquiv f n) := by
  apply Lp.ext
  filter_upwards [wholeSpaceCellSequenceEquiv_ae (wholeSpaceFieldEntry A hA i j f) n,
    ae_translate_cell_of_ae (wholeSpaceFieldEntry_ae A hA i j f) n,
    wholeSpaceCellSequenceEquiv_ae f n, fundamentalCellFieldEntry_ae A hA i j (wholeSpaceCellSequenceEquiv f n)]
    with x h0 h1 h2 h3
  simp only [h0,h1,h2,h3,torusProjection_lattice_add]

theorem blochFibreGauge_fieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3)
    (k : Phase) (u : FundamentalCellL2) :
    blochFibreGauge k (fundamentalCellFieldEntry A hA i j u) =
      fundamentalCellFieldEntry A hA i j (blochFibreGauge k u) := by
  apply Lp.ext
  filter_upwards [blochFibreGauge_ae k (fundamentalCellFieldEntry A hA i j u),
    fundamentalCellFieldEntry_ae A hA i j (blochFibreGauge k u),blochFibreGauge_ae k u,
    fundamentalCellFieldEntry_ae A hA i j u] with x h0 h1 h2 h3
  simp only [h0,h1,h2,h3]
  ring

/-- For every bounded measurable torus tensor, each of the nine periodically
lifted coefficient multipliers is transformed into the same multiplier in
every Bloch fibre, in the sense of equality of Hilbert-valued L² vectors. -/
theorem wholeSpaceBlochEquiv_fieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : WholeSpaceL2) :
    wholeSpaceBlochEquiv (wholeSpaceFieldEntry A hA i j f) =
      (fundamentalCellFieldEntry A hA i j).compLpL 2 volume (wholeSpaceBlochEquiv f) := by
  let T := fundamentalCellFieldEntry A hA i j
  let v := vectorFourierEquiv FundamentalCellL2 (wholeSpaceCellSequenceEquiv f)
  have hv := vectorFourierEquiv_cellOperator FundamentalCellL2 T _ _
    (wholeSpaceCellSequenceEquiv_fieldEntry A hA i j f)
  refine (congrArg (fun z => blochFieldGaugeEquiv z) hv).trans ?_
  apply Lp.ext
  filter_upwards [blochFieldGaugeEquiv_ae (T.compLpL 2 volume v),T.coeFn_compLp v,
    T.coeFn_compLp (blochFieldGaugeEquiv v),blochFieldGaugeEquiv_ae v] with q h0 h1 h2 h3
  change blochFieldGaugeEquiv (T.compLpL 2 volume v) q = T.compLp (blochFieldGaugeEquiv v) q
  rw [h0,h2,h3]
  change blochFibreGauge (blochPhaseLift q) (T.compLp v q) = T (blochFibreGauge (blochPhaseLift q) (v q))
  rw [h1]
  exact blochFibreGauge_fieldEntry A hA i j _ _

/-- The projection from the half-open spatial cell to the physical torus. -/
def spatialCellProjectionEquiv : BlochCellPoint ≃ᵐ Cell := by
  let f := fun y : BlochCellPoint => torusProjection y.1
  have hbij : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      funext i
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1:ℝ)) (a := 0) (by simpa using x.2 i)
        (by simpa using y.2 i)).mp
      exact congrFun he i
    · intro q
      obtain ⟨y,rfl⟩ := torusProjection_quotient.surjective q
      obtain ⟨n,hn,_⟩ := unique_translate_cube y
      exact ⟨⟨_,hn⟩,torusProjection_lattice_add n y⟩
  letI : StandardBorelSpace BlochCellPoint := measurableSet_halfOpenUnitCube.standardBorel
  let e := Equiv.ofBijective f hbij
  have hm : Measurable f := blochCellProjection_measurePreserving.measurable
  refine ⟨e,hm,(hm.measurableEmbedding hbij.injective).measurable_comp_iff.mp ?_⟩
  exact (show f ∘ e.symm = id from funext e.apply_symm_apply) ▸ measurable_id

theorem spatialCellProjectionEquiv_measurePreserving :
    MeasurePreserving spatialCellProjectionEquiv blochCellMeasure (volume : Measure Cell) :=
  blochCellProjection_measurePreserving

/-- The restriction used in the core graph is a unitary equivalence. -/
def periodicCellRestrictionEquiv : CellL2 ≃ₗᵢ[ℂ] FundamentalCellL2 where
  __ := Lp.compMeasurePreservingₗᵢ ℂ spatialCellProjectionEquiv spatialCellProjectionEquiv_measurePreserving
  invFun := Lp.compMeasurePreserving spatialCellProjectionEquiv.symm
    (spatialCellProjectionEquiv_measurePreserving.symm spatialCellProjectionEquiv)
  left_inv f := by
    change (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving spatialCellProjectionEquiv
      spatialCellProjectionEquiv_measurePreserving f)) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp
  right_inv g := by
    change (Lp.compMeasurePreserving spatialCellProjectionEquiv spatialCellProjectionEquiv_measurePreserving
      (Lp.compMeasurePreserving _ _ g)) = g
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp

theorem periodicCellRestriction_fieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3) (u : CellL2) :
    periodicCellRestriction (fieldEntryCLM A hA i j u) =
      fundamentalCellFieldEntry A hA i j (periodicCellRestriction u) := by
  apply Lp.ext
  filter_upwards [periodicCellRestriction_ae (fieldEntryCLM A hA i j u),periodicCellRestriction_ae u,
    blochCellProjection_measurePreserving.quasiMeasurePreserving.ae (fieldEntryCLM_ae A hA i j u),
    fundamentalCellFieldEntry_ae A hA i j (periodicCellRestriction u)] with y h0 h1 h2 h3
  exact h0.trans (h2.trans ((congrArg (fun c : ℂ => (A (torusProjection y.1) i j : ℂ)*c) h1.symm).trans h3.symm))

private def fibrewiseLpEquiv {X H J : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup J] [NormedSpace ℂ J] (e : H ≃ₗᵢ[ℂ] J) :
    Lp H 2 μ ≃ₗᵢ[ℂ] Lp J 2 μ where
  toLinearEquiv := {
    (e.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ).toLinearMap with
    invFun := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp
    left_inv f := by
      apply Lp.ext
      filter_upwards [e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
        (e.toContinuousLinearEquiv.toContinuousLinearMap.compLp f),
        e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f] with x h1 h2
      exact h1.trans ((congrArg e.symm h2).trans (e.symm_apply_apply _))
    right_inv f := by
      apply Lp.ext
      filter_upwards [e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
        (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLp f),
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f] with x h1 h2
      exact h1.trans ((congrArg e h2).trans (e.apply_symm_apply _)) }
  norm_map' f := by
    have h : ∀ᵐ x ∂μ, ‖(e.toContinuousLinearEquiv.toContinuousLinearMap.compLp f) x‖ = ‖f x‖ :=
      (e.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp f).mono fun x hx =>
        (congrArg norm hx).trans (e.norm_map _)
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ hx => hx.ge))

/-- The unitary with target fibres on the periodic torus, exactly the L²
fibres in which the Fourier graph and coefficient forms are defined. -/
def periodicWholeSpaceBlochEquiv : WholeSpaceL2 ≃ₗᵢ[ℂ] BlochPhaseL2 CellL2 :=
  wholeSpaceBlochEquiv.trans (fibrewiseLpEquiv volume periodicCellRestrictionEquiv.symm)

theorem periodicWholeSpaceBlochEquiv_ae (u : WholeSpaceL2) :
    ∀ᵐ q : Cell ∂volume, periodicCellRestriction (periodicWholeSpaceBlochEquiv u q) = wholeSpaceBlochEquiv u q := by
  have h := periodicCellRestrictionEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp
    (wholeSpaceBlochEquiv u)
  exact h.mono fun q hq => (congrArg periodicCellRestrictionEquiv hq).trans
    (periodicCellRestrictionEquiv.apply_symm_apply _)

theorem periodicWholeSpaceBlochEquiv_fieldEntry (A : Field) (hA : BoundedField A) (i j : Fin 3) (f : WholeSpaceL2) :
    periodicWholeSpaceBlochEquiv (wholeSpaceFieldEntry A hA i j f) =
      (fieldEntryCLM A hA i j).compLpL 2 volume (periodicWholeSpaceBlochEquiv f) := by
  let B := fundamentalCellFieldEntry A hA i j
  have he := wholeSpaceBlochEquiv_fieldEntry A hA i j f
  apply Lp.ext
  filter_upwards [periodicWholeSpaceBlochEquiv_ae (wholeSpaceFieldEntry A hA i j f),
    periodicWholeSpaceBlochEquiv_ae f, B.coeFn_compLp (wholeSpaceBlochEquiv f),
    (fieldEntryCLM A hA i j).coeFn_compLp (periodicWholeSpaceBlochEquiv f)] with q h0 h1 h2 h3
  apply periodicCellRestriction.injective
  change periodicCellRestriction (periodicWholeSpaceBlochEquiv (wholeSpaceFieldEntry A hA i j f) q) =
    periodicCellRestriction ((fieldEntryCLM A hA i j).compLp (periodicWholeSpaceBlochEquiv f) q)
  rw [h0, he, h3, periodicCellRestriction_fieldEntry, h1]
  exact h2

/-- On the smooth compactly supported core, all three momenta and the
value have the same phasewise representative in the actual periodic graph. -/
theorem periodicWholeSpaceBlochCore_graph (f : Phase → ℂ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∀ᵐ q : Cell ∂volume, ∃ w : formGraph (blochPhaseLift q),
      periodicWholeSpaceBlochEquiv (wholeSpaceCore f hf hs) q = formGraphValue _ w ∧
      ∀ j, periodicWholeSpaceBlochEquiv (wholeSpaceCoreMomentum f hf hs j) q = formGraphGrad _ j w := by
  filter_upwards [wholeSpaceBlochCore_graph f hf hs, periodicWholeSpaceBlochEquiv_ae (wholeSpaceCore f hf hs),
    ae_all_iff.mpr (fun j => periodicWholeSpaceBlochEquiv_ae (wholeSpaceCoreMomentum f hf hs j))]
    with q h hv hg
  obtain ⟨w,hw,hd⟩ := h
  exact ⟨w,periodicCellRestriction.injective (hv.trans hw),fun j =>
    periodicCellRestriction.injective ((hg j).trans (hd j))⟩

end PeriodicAcoustic
