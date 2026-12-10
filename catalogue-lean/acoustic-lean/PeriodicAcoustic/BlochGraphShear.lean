import PeriodicAcoustic.BlochGraphDensity
import PeriodicAcoustic.BlochGaugeUnitary
import PeriodicAcoustic.FormGraphShift
import Mathlib.MeasureTheory.Function.Holder

/-! Fixed graph coordinates for the varying Bloch form domains. The
angular phase is a bounded measurable function on the Brillouin torus. -/

noncomputable section
open MeasureTheory UnitAddTorus Filter Set
open scoped ENNReal BigOperators Topology
namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev PhaseGraphData := Option (Fin 3) → BlochPhaseL2 CellL2

theorem blochPhaseLift_abs_le_pi (q : Cell) (j : Fin 3) : |blochPhaseLift q j| ≤ Real.pi := by
  let y := measurableEquivPiIoc (fun _ : Fin 3 => -(1/2:ℝ)) q
  have hj := y.2 j
  change -(1/2:ℝ) < y.1 j ∧ y.1 j ≤ -(1/2:ℝ) + 1 at hj
  change |(2*Real.pi)*y.1 j| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
  have h : |y.1 j| ≤ 1/2 := abs_le.mpr ⟨hj.1.le, by linarith [hj.2]⟩
  nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)]

private theorem liftMemLp (j : Fin 3) : MemLp (fun q : Cell => ((blochPhaseLift q j : ℝ):ℂ)) ∞ volume := by
  apply memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp
    ((measurable_pi_apply j).comp blochPhaseLift_measurable)).aestronglyMeasurable Real.pi
  exact Eventually.of_forall fun q => by
    change ‖((blochPhaseLift q j : ℝ) : ℂ)‖ ≤ Real.pi
    simpa only [Complex.norm_real,Real.norm_eq_abs] using blochPhaseLift_abs_le_pi q j

private def liftScalar (j : Fin 3) : Lp ℂ ∞ (volume : Measure Cell) := (liftMemLp j).toLp _

/-- Multiply a cell section by the jth angular phase. -/
def phaseLiftMultiplier (j : Fin 3) : BlochPhaseL2 CellL2 →L[ℂ] BlochPhaseL2 CellL2 :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := CellL2)).holderL volume ∞ 2 2 (liftScalar j)

theorem phaseLiftMultiplier_ae (j : Fin 3) (f : BlochPhaseL2 CellL2) :
    (phaseLiftMultiplier j f : Cell → CellL2) =ᵐ[volume] fun q => ((blochPhaseLift q j : ℝ):ℂ) • f q := by
  have h := (ContinuousLinearMap.lsmul ℂ ℂ (E := CellL2)).coeFn_holder (r := 2) (liftScalar j) f
  filter_upwards [h,(liftMemLp j).coeFn_toLp] with q hq hh
  change phaseLiftMultiplier j f q = liftScalar j q • f q at hq
  exact hq.trans (congrArg (fun z : ℂ => z • f q) hh)

private def fixedVal : FixedGraphSections 0 →L[ℂ] BlochPhaseL2 CellL2 :=
  (formGraphValue 0).compLpL 2 volume

private def fixedGrad (j : Fin 3) : FixedGraphSections 0 →L[ℂ] BlochPhaseL2 CellL2 :=
  (formGraphGrad 0 j).compLpL 2 volume

/-- Send one Bochner section in the fixed graph to the four physical
coordinate sections for the phase-dependent shifted graph. -/
def phaseGraphSectionMap : FixedGraphSections 0 →L[ℂ] PhaseGraphData :=
  ContinuousLinearMap.pi (fun j : Option (Fin 3) => j.elim fixedVal
    (fun i => fixedGrad i + (phaseLiftMultiplier i).comp fixedVal))

private theorem grad_zero_shift (k : Phase) (u : formGraph 0) (j : Fin 3) :
    (formGraphShift 0 k u).1 (some j) = formGraphGrad 0 j u + (k j : ℂ) • formGraphValue 0 u :=
  (formGraphGrad_shift 0 k u j).trans
    (congrArg (fun t : ℝ => formGraphGrad 0 j u + (t : ℂ) • formGraphValue 0 u) (sub_zero (k j)))

theorem phaseGraphSectionMap_ae (F : FixedGraphSections 0) :
    ∀ᵐ q : Cell ∂volume, ∀ j : Option (Fin 3),
      phaseGraphSectionMap F j q = (formGraphShift 0 (blochPhaseLift q) (F q)).1 j := by
  have hp (j : Fin 3) : ∀ᵐ q : Cell ∂volume, phaseGraphSectionMap F (some j) q =
      formGraphGrad 0 j (F q) + ((blochPhaseLift q j : ℝ):ℂ) • formGraphValue 0 (F q) := by
    filter_upwards [(formGraphValue 0).coeFn_compLp F,(formGraphGrad 0 j).coeFn_compLp F,
      Lp.coeFn_add (fixedGrad j F) (phaseLiftMultiplier j (fixedVal F)),phaseLiftMultiplier_ae j (fixedVal F)]
      with q hv hg hsum hm
    change (fixedGrad j F + phaseLiftMultiplier j (fixedVal F)) q = _
    change fixedVal F q = _ at hv
    change fixedGrad j F q = _ at hg
    rw [hsum,Pi.add_apply,hg,hm,hv]
  filter_upwards [(formGraphValue 0).coeFn_compLp F,ae_all_iff.mpr hp] with q hv hg
  rintro (_ | j)
  · exact hv.trans (formGraphValue_shift 0 (blochPhaseLift q) (F q)).symm
  · exact (hg j).trans (grad_zero_shift (blochPhaseLift q) (F q) j).symm

theorem formGraphShift_mode (k : Phase) (n : Index) :
    formGraphShift 0 k (phaseGraphMode 0 n) = phaseGraphMode k n := by
  apply Subtype.ext
  apply PiLp.ext
  rintro (_ | j)
  · change formGraphValue k (formGraphShift 0 k (phaseGraphMode 0 n)) = formGraphValue k (phaseGraphMode k n)
    exact (formGraphValue_shift 0 k (phaseGraphMode 0 n)).trans
      ((phaseGraphMode_value 0 n).trans (phaseGraphMode_value k n).symm)
  · change formGraphGrad k j (formGraphShift 0 k (phaseGraphMode 0 n)) = formGraphGrad k j (phaseGraphMode k n)
    rw [formGraphGrad_shift,phaseGraphMode_grad,phaseGraphMode_grad,phaseGraphMode_value, ← add_smul]
    simp only [momentum,Pi.zero_apply,add_zero,sub_zero,Complex.ofReal_add]

/-- The shifted indicator test is exactly the angular indicator times the
spatial Fourier mode in the physical fibre at q, including all derivatives. -/
theorem phaseGraphSectionMap_indicator_ae {s : Set Cell} (hs : MeasurableSet s) (n : Index) :
    ∀ᵐ q : Cell ∂volume, ∀ j : Option (Fin 3),
      phaseGraphSectionMap (graphIndicator 0 hs (phaseGraphMode 0 n)) j q =
        s.indicator (fun p => (phaseGraphMode (blochPhaseLift p) n).1 j) q := by
  filter_upwards [phaseGraphSectionMap_ae (graphIndicator 0 hs (phaseGraphMode 0 n)),
    @indicatorConstLp_coeFn _ _ _ 2 volume _ s hs (measure_ne_top volume s) (phaseGraphMode 0 n)] with q h hq
  intro j
  change graphIndicator 0 hs (phaseGraphMode 0 n) q = _ at hq
  rw [h,hq]
  by_cases hh : q ∈ s
  · simp only [indicator_of_mem hh,formGraphShift_mode]
  · simp only [indicator_of_notMem hh,map_zero]; rfl

private def unshift (G : PhaseGraphData) : PhaseGraphData :=
  fun j => j.elim (G none) (fun i => G (some i) - phaseLiftMultiplier i (G none))

private theorem unshift_ae (G : PhaseGraphData) : ∀ᵐ q : Cell ∂volume, ∀ j : Fin 3,
    unshift G (some j) q = G (some j) q - ((blochPhaseLift q j : ℝ):ℂ) • G none q := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [Lp.coeFn_sub (G (some j)) (phaseLiftMultiplier j (G none)),phaseLiftMultiplier_ae j (G none)]
    with q h₁ h₂
  change (G (some j) - phaseLiftMultiplier j (G none)) q = _
  rw [h₁,Pi.sub_apply,h₂]

private def graphSlot (i : Option (Fin 3)) : CellL2 →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j : Option (Fin 3) => if j=i then ContinuousLinearMap.id ℂ CellL2 else 0))

private theorem graphSlot_apply (i j : Option (Fin 3)) (x : CellL2) :
    graphSlot i x j = if j=i then x else 0 := by
  change (if j=i then ContinuousLinearMap.id ℂ CellL2 else 0) x = _
  split <;> rfl

private def packPhase (G : PhaseGraphData) : BlochPhaseL2 FormAmbient :=
  ∑ i, (graphSlot i).compLpL 2 volume (G i)

private theorem packPhase_ae (G : PhaseGraphData) : ∀ᵐ q : Cell ∂volume, ∀ i, packPhase G q i = G i q := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => (graphSlot i).compLpL 2 volume (G i)),
    ae_all_iff.mpr (fun i => (graphSlot i).coeFn_compLp (G i))] with q hsum hslot
  intro i
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Fin 3) => CellL2) i) (packPhase G q) = _
  change packPhase G q = _ at hsum
  rw [hsum, Finset.sum_apply, map_sum]
  have hslot' (l : Option (Fin 3)) : (graphSlot l).compLpL 2 volume (G l) q = graphSlot l (G l q) := hslot l
  simp only [hslot', PiLp.proj_apply, graphSlot_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private def dataSlot (j : Option (Fin 3)) : PhaseGraphData →L[ℂ] BlochPhaseL2 CellL2 :=
  ContinuousLinearMap.proj j

private def unshiftL : PhaseGraphData →L[ℂ] PhaseGraphData :=
  ContinuousLinearMap.pi (fun j : Option (Fin 3) => j.elim (dataSlot none)
    fun i => dataSlot (some i) - (phaseLiftMultiplier i).comp (dataSlot none))

private def packPhaseL : PhaseGraphData →L[ℂ] BlochPhaseL2 FormAmbient :=
  ∑ i : Option (Fin 3), ((graphSlot i).compLpL 2 volume).comp (ContinuousLinearMap.proj i)

/-- Bounded reconstruction on all ambient coordinate fields. It projects
the unshifted tuple onto the fixed graph. -/
def phaseGraphSectionRecover : PhaseGraphData →L[ℂ] FixedGraphSections 0 :=
  ((formGraph 0).orthogonalProjectionOnto.compLpL 2 volume).comp (packPhaseL.comp unshiftL)

private theorem packPhaseL_apply (G : PhaseGraphData) : packPhaseL G = packPhase G := by
  simp only [packPhaseL,sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,packPhase]

theorem phaseGraphSectionMap_recover (G : PhaseGraphData)
    (hG : ∀ᵐ q : Cell ∂volume, ∃ u : formGraph (blochPhaseLift q), ∀ j, G j q = u.1 j) :
    phaseGraphSectionMap (phaseGraphSectionRecover G) = G := by
  have hU : unshiftL G = unshift G := by funext j; cases j <;> rfl
  simp only [phaseGraphSectionRecover,ContinuousLinearMap.comp_apply,packPhaseL_apply,hU]
  let W := packPhase (unshift G)
  let F := (formGraph 0).orthogonalProjectionOnto.compLpL 2 volume W
  change phaseGraphSectionMap F = G
  funext j
  apply Lp.ext
  filter_upwards [hG,phaseGraphSectionMap_ae F,unshift_ae G,packPhase_ae (unshift G),
    (formGraph 0).orthogonalProjectionOnto.coeFn_compLp W] with q h hF hu hp hproj
  obtain ⟨u,hh⟩ := h
  let v := formGraphShift (blochPhaseLift q) 0 u
  have hw : W q = v.1 := by
    apply PiLp.ext
    rintro (_ | i)
    · change packPhase (unshift G) q none = formGraphValue 0 v
      rw [hp]
      exact (hh none).trans (formGraphValue_shift _ _ u).symm
    · change packPhase (unshift G) q (some i) = formGraphGrad 0 i v
      rw [hp,hu,hh,hh]
      simp only [v,formGraphGrad_shift,Pi.zero_apply,sub_eq_add_neg,zero_add,Complex.ofReal_neg,neg_smul]
      rfl
  change F q = (formGraph 0).orthogonalProjectionOnto (W q) at hproj
  rw [hw,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hproj
  rw [hF,hproj]
  have hv : formGraphShift 0 (blochPhaseLift q) v = u :=
    (formGraphShift (blochPhaseLift q) 0).symm_apply_apply u
  rw [hv,hh]

/-- The range is exactly the almost-everywhere family of physical
phase-dependent graphs. The proof explicitly constructs a measurable
section by subtracting the twist and orthogonally projecting. -/
theorem phaseGraphSectionMap_range (G : PhaseGraphData) :
    (∃ F : FixedGraphSections 0, phaseGraphSectionMap F = G) ↔
      ∀ᵐ q : Cell ∂volume, ∃ u : formGraph (blochPhaseLift q), ∀ j, G j q = u.1 j := by
  constructor
  · rintro ⟨F,rfl⟩
    exact (phaseGraphSectionMap_ae F).mono (fun q hq => ⟨_,hq⟩)
  · intro hG
    exact ⟨_,phaseGraphSectionMap_recover G hG⟩

theorem phaseGraphSectionMap_injective : Function.Injective phaseGraphSectionMap := by
  intro f g hh
  apply Lp.ext
  have hcoords (j : Option (Fin 3)) (q : Cell) : phaseGraphSectionMap f j q = phaseGraphSectionMap g j q :=
    congrArg (fun z : PhaseGraphData => z j q) hh
  filter_upwards [phaseGraphSectionMap_ae f,phaseGraphSectionMap_ae g] with q hf hg
  apply (formGraphShift 0 (blochPhaseLift q)).injective
  apply Subtype.ext
  exact PiLp.ext (fun j => (hf j).symm.trans ((hcoords j q).trans (hg j)))

@[simp] theorem phaseGraphSectionRecover_map (F : FixedGraphSections 0) :
    phaseGraphSectionRecover (phaseGraphSectionMap F) = F :=
  phaseGraphSectionMap_injective (phaseGraphSectionMap_recover _ ((phaseGraphSectionMap_range _).mp ⟨F,rfl⟩))

/-- Testing the shifted indicator modes suffices for any closed linear
constraint on the four physical Bloch graph coordinates. -/
theorem mem_closed_of_phaseGraphIndicators (K : Submodule ℂ PhaseGraphData) (hK : IsClosed (K : Set PhaseGraphData))
    (hmode : ∀ (s : Set Cell) (hs : MeasurableSet s) (n : Index),
      phaseGraphSectionMap (graphIndicator 0 hs (phaseGraphMode 0 n)) ∈ K)
    (G : PhaseGraphData) (hG : ∀ᵐ q : Cell ∂volume, ∃ u : formGraph (blochPhaseLift q), ∀ j, G j q = u.1 j) :
    G ∈ K := by
  obtain ⟨F,rfl⟩ := (phaseGraphSectionMap_range G).mpr hG
  let P := K.comap phaseGraphSectionMap.toLinearMap
  have hP : IsClosed (P : Set (FixedGraphSections 0)) := hK.preimage phaseGraphSectionMap.continuous
  have he := eq_top_of_graphIndicators 0 P hP hmode
  exact (show F ∈ P by rw [he]; exact Submodule.mem_top)

end PeriodicAcoustic
