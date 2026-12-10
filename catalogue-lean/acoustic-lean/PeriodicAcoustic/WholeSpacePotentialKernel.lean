import PeriodicAcoustic.PotentialAlmostEveryPhase
import PeriodicAcoustic.FlatEigenEquivalence

/-! The almost-everywhere Bloch direct integral of a physical bounded
periodic potential, including the equivalence of flat energies and
nonzero whole-space weak states. -/

noncomputable section

open MeasureTheory Filter UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem potentialConstantField_bounded (V : Cell → ℝ) (hV : BoundedPotential V) :
    BoundedField (fun x _ _ => V x) := by
  refine ⟨fun _ _ => hV.measurable,?_⟩
  obtain ⟨b,hb⟩ := hV.bound
  exact ⟨b,fun _ _ => hb⟩

/-- The physical whole-space multiplier by the periodic lift of V. -/
def wholeSpacePotentialMultiplier (V : Cell → ℝ) (hV : BoundedPotential V) :
    WholeSpaceL2 →L[ℂ] WholeSpaceL2 :=
  wholeSpaceFieldEntry (fun x _ _ => V x) (potentialConstantField_bounded V hV) 0 0

theorem wholeSpacePotentialMultiplier_ae (V : Cell → ℝ) (hV : BoundedPotential V) (u : WholeSpaceL2) :
    ∀ᵐ x ∂(volume : Measure Phase), wholeSpacePotentialMultiplier V hV u x =
      (V (torusProjection x) : ℂ)*u x :=
  wholeSpaceFieldEntry_ae _ _ _ _ _

theorem wholeSpacePotentialMultiplier_bloch (V : Cell → ℝ) (hV : BoundedPotential V)
    (u : WholeSpaceL2) :
    ∀ᵐ q : Cell ∂volume,
      periodicWholeSpaceBlochEquiv (wholeSpacePotentialMultiplier V hV u) q =
        potentialOperator V hV (periodicWholeSpaceBlochEquiv u q) := by
  have h := periodicWholeSpaceBlochEquiv_fieldEntry (fun x _ _ => V x)
    (potentialConstantField_bounded V hV) 0 0 u
  change periodicWholeSpaceBlochEquiv (wholeSpacePotentialMultiplier V hV u) =
    (potentialOperator V hV).compLpL 2 volume (periodicWholeSpaceBlochEquiv u) at h
  rw [h]
  exact (potentialOperator V hV).coeFn_compLp (periodicWholeSpaceBlochEquiv u)

theorem presentWithPotential_iff_realFibreGraph
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) :
    PresentWithPotential A W k E ↔
      ∃ x : CellL2, x ≠ 0 ∧ (x,(E:ℂ) • x-W x) ∈ (realFibreOperator A hA a ha hell k).graph := by
  constructor
  · rintro ⟨u,hu,hw⟩
    refine ⟨u.val,hu,(realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mpr ⟨u,rfl,?_⟩⟩
    intro v
    rw [inner_sub_right,inner_smul_right]
    exact eq_sub_of_add_eq (hw v)
  · rintro ⟨x,hx,hg⟩
    obtain ⟨u,hu,h⟩ := (realFibreOperator_mem_graph_iff_weak A hA a ha hell k _ _).mp hg
    refine ⟨u,hu ▸ hx,fun v => ?_⟩
    rw [h,hu,inner_sub_right,inner_smul_right,sub_add_cancel]

private def potentialFibreEigenTest
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) (k : Phase) : CellL2 →L[ℂ] CellL2 :=
  (fibreResolvent A hA a ha hell k).comp ((1+(E:ℂ)) • 1-W)-1

private theorem potentialFibreEigenTest_continuous
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (E : ℝ) :
    Continuous (potentialFibreEigenTest A hA a ha hell W E) :=
  ((continuous_fibreResolvent A hA a ha hell).clm_comp continuous_const).sub continuous_const

private theorem potentialFibreEigenTest_eq_zero_iff_graph
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (W : CellL2 →L[ℂ] CellL2) (k : Phase) (E : ℝ) (x : CellL2) :
    potentialFibreEigenTest A hA a ha hell W E k x = 0 ↔
      (x,(E:ℂ) • x-W x) ∈ (realFibreOperator A hA a ha hell k).graph := by
  let R := fibreResolvent A hA a ha hell k
  let v := (1+(E:ℂ)) • x-W x
  simp only [potentialFibreEigenTest,sub_apply,ContinuousLinearMap.comp_apply,smul_apply,
    one_apply_eq_self,sub_eq_zero,realFibreOperator,mem_shiftedInversePMap_graph]
  change R v = x ↔ ∃ f, R f = x ∧ f-x = (E:ℂ) • x-W x
  have h (f : CellL2) : f-x = (E:ℂ) • x-W x ↔ f = v := by
    rw [sub_eq_iff_eq_add]
    dsimp only [v]
    rw [add_smul,one_smul]
    abel_nf
  constructor
  · exact fun hv => ⟨v,hv,(h _).mpr rfl⟩
  · rintro ⟨f,hf,hg⟩
    rwa [(h f).mp hg] at hf

/-- The whole-space and fibre graphs match also with the potential on
the right of the Schrödinger eigen-equation. -/
theorem wholeSpaceOperator_potentialGraph_iff_ae_bloch
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (V : Cell → ℝ) (hV : BoundedPotential V) (E : ℝ) (x : WholeSpaceL2) :
    (x,(E:ℂ) • x-wholeSpacePotentialMultiplier V hV x) ∈ (wholeSpaceOperator A hA a ha hell).graph ↔
      ∀ᵐ q : Cell ∂volume,
        let u := periodicWholeSpaceBlochEquiv x q
        (u,(E:ℂ) • u-potentialOperator V hV u) ∈ (realFibreOperator A hA a ha hell (blochPhaseLift q)).graph := by
  let B := periodicWholeSpaceBlochEquiv
  rw [wholeSpaceOperator_graph_iff_ae_bloch]
  change (∀ᵐ q : Cell ∂volume, (B x q,B ((E:ℂ) • x-wholeSpacePotentialMultiplier V hV x) q) ∈ _) ↔ _
  rw [map_sub,map_smul]
  have hae := wholeSpacePotentialMultiplier_bloch V hV x
  apply eventually_congr
  filter_upwards [hae,Lp.coeFn_sub ((E:ℂ) • B x) (B (wholeSpacePotentialMultiplier V hV x)),
    Lp.coeFn_smul (E:ℂ) (B x)] with q hq hsub hsmul
  simp only [Pi.sub_apply,Pi.smul_apply] at hsub hsmul
  rw [hsub,hsmul,hq]

/-- The physical whole-space weak equation with bounded scalar potential. -/
def WholeSpaceWeakPresentWithPotential
    (A : Field) (hA : BoundedField A) (V : Cell → ℝ) (hV : BoundedPotential V) (E : ℝ) : Prop :=
  ∃ u : wholeSpaceGraph, wholeSpaceGraphValue u ≠ 0 ∧
    ∀ v : wholeSpaceGraph,
      wholeSpaceEnergyForm A hA (wholeSpaceGraphData v) (wholeSpaceGraphData u) +
        inner ℂ (wholeSpaceGraphValue v) (wholeSpacePotentialMultiplier V hV (wholeSpaceGraphValue u)) =
        (E:ℂ)*inner ℂ (wholeSpaceGraphValue v) (wholeSpaceGraphValue u)

theorem wholeSpaceWeakPresentWithPotential_iff_graph
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (V : Cell → ℝ) (hV : BoundedPotential V) (E : ℝ) :
    WholeSpaceWeakPresentWithPotential A hA V hV E ↔
      ∃ x : WholeSpaceL2, x ≠ 0 ∧
        (x,(E:ℂ) • x-wholeSpacePotentialMultiplier V hV x) ∈ (wholeSpaceOperator A hA a ha hell).graph := by
  constructor
  · rintro ⟨u,hu,he⟩
    refine ⟨wholeSpaceGraphValue u,hu,?_⟩
    apply (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hell _ _).mpr
    refine ⟨u,rfl,fun v => ?_⟩
    rw [inner_sub_right,inner_smul_right]
    exact eq_sub_of_add_eq (he v)
  · rintro ⟨x,hx,hg⟩
    obtain ⟨u,hu,he⟩ := (wholeSpaceOperator_mem_graph_iff_weak A hA a ha hell _ _).mp hg
    refine ⟨u,hu ▸ hx,fun v => ?_⟩
    rw [he,hu,inner_sub_right,inner_smul_right,sub_add_cancel]

/-- Flatness with a bounded real periodic potential is equivalent to a
nonzero physical weak state in the whole space. -/
theorem flatWithPotential_iff_wholeSpaceWeakPresent
    (A : Field) (hA : BoundedField A) (a : ℝ) (ha : 0 < a) (hell : RealElliptic A a)
    (V : Cell → ℝ) (hV : BoundedPotential V) (E : ℝ) :
    (∀ k : Phase, PresentWithPotential A (potentialOperator V hV) k E) ↔
      WholeSpaceWeakPresentWithPotential A hA V hV E := by
  rw [wholeSpaceWeakPresentWithPotential_iff_graph A hA a ha hell V hV E]
  let W := potentialOperator V hV
  constructor
  · intro hflat
    let T (q : Cell) := potentialFibreEigenTest A hA a ha hell W E (blochPhaseLift q)
    have hT : AEStronglyMeasurable T (volume : Measure Cell) :=
      (potentialFibreEigenTest_continuous A hA a ha hell W E).comp_aestronglyMeasurable
        blochPhaseLift_measurable.aestronglyMeasurable
    have hk : ∀ᵐ q : Cell ∂volume, ∃ v : CellL2, v ≠ 0 ∧ T q v = 0 := by
      apply Eventually.of_forall
      intro q
      obtain ⟨x,hx,hg⟩ :=
        (presentWithPotential_iff_realFibreGraph A hA a ha hell W (blochPhaseLift q) E).mp (hflat _)
      exact ⟨x,hx,(potentialFibreEigenTest_eq_zero_iff_graph A hA a ha hell W _ _ _).mpr hg⟩
    obtain ⟨g,hg,hker⟩ := exists_nonzero_Lp_kernel_section_of_total (volume : Measure Cell) T hT
      (mFourierBasis : Index → CellL2) mFourierBasis.dense_span hk.frequently
    let B := periodicWholeSpaceBlochEquiv
    let x := B.symm g
    have hx : B x = g := B.apply_symm_apply g
    refine ⟨x,fun h => hg (hx.symm.trans (h ▸ B.map_zero)),?_⟩
    apply (wholeSpaceOperator_potentialGraph_iff_ae_bloch A hA a ha hell V hV E x).mpr
    change ∀ᵐ q : Cell ∂volume, (B x q,(E:ℂ) • B x q-W (B x q)) ∈ _
    rw [hx]
    exact hker.mono fun q h =>
      (potentialFibreEigenTest_eq_zero_iff_graph A hA a ha hell W _ _ _).mp h
  · rintro ⟨x,hx,hg⟩
    by_contra! h
    have hOmit := ae_blochPhaseLift_omitted_withPotential A hA a ha hell W E h
    have he := (wholeSpaceOperator_potentialGraph_iff_ae_bloch A hA a ha hell V hV E x).mp hg
    have hZero : periodicWholeSpaceBlochEquiv x = 0 := by
      apply Lp.ext
      filter_upwards [hOmit,he,Lp.coeFn_zero CellL2 2 (volume : Measure Cell)] with q hq he hz
      rw [hz]
      by_contra hn
      exact hq ((presentWithPotential_iff_realFibreGraph A hA a ha hell W (blochPhaseLift q) E).mpr
        ⟨_,hn,he⟩)
    exact hx (periodicWholeSpaceBlochEquiv.injective (hZero.trans periodicWholeSpaceBlochEquiv.map_zero.symm))

end PeriodicAcoustic
