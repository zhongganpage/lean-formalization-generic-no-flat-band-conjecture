import PeriodicAcoustic.TorusJacobian
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Lebesgue space decomposed into the lattice index and one half-open cell.
This is the geometric first step of the whole-space Bloch transform. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev BlochCellPoint := ↥halfOpenUnitCube

def blochCellMeasure : Measure BlochCellPoint :=
  Measure.comap Subtype.val (volume : Measure Phase)

theorem blochCellMeasure_univ : blochCellMeasure univ = 1 := by
  have h : (∫⁻ y : BlochCellPoint, 1 ∂blochCellMeasure) = ∫⁻ x in halfOpenUnitCube, 1 :=
    lintegral_subtype_comap measurableSet_halfOpenUnitCube (fun _ => 1)
  simp only [lintegral_const, one_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [h]
  have hQ : halfOpenUnitCube = univ.pi (fun i : Fin 3 => Ioc ((0 : Phase) i) ((1 : Phase) i)) := by
    ext x
    simp [halfOpenUnitCube]
  rw [hQ, Real.volume_pi_Ioc]
  simp

instance : IsProbabilityMeasure blochCellMeasure := ⟨blochCellMeasure_univ⟩

def blochCellAddition (p : Index × BlochCellPoint) : Phase := latticeEmbedding p.1 + p.2.1

private theorem latticeEmbedding_injective : Function.Injective latticeEmbedding := by
  intro n m h
  funext i
  exact Int.cast_injective (congrFun h i)

theorem blochCellAddition_bijective : Function.Bijective blochCellAddition := by
  constructor
  · rintro ⟨n, x⟩ ⟨m, y⟩ h
    let z := blochCellAddition (n, x)
    have hx : latticeEmbedding (-n) + z ∈ halfOpenUnitCube := by
      change latticeEmbedding (-n) + (latticeEmbedding n + x.1) ∈ halfOpenUnitCube
      rw [map_neg, neg_add_cancel_left]
      exact x.2
    have hy : latticeEmbedding (-m) + z ∈ halfOpenUnitCube := by
      change latticeEmbedding (-m) + blochCellAddition (n,x) ∈ halfOpenUnitCube
      rw [h]
      change latticeEmbedding (-m) + (latticeEmbedding m + y.1) ∈ halfOpenUnitCube
      rw [map_neg, neg_add_cancel_left]
      exact y.2
    have hn : n = m := neg_injective ((unique_translate_cube z).unique hx hy)
    refine Prod.ext hn (Subtype.ext ?_)
    change latticeEmbedding n + x.1 = latticeEmbedding m + y.1 at h
    rwa [hn, add_left_cancel_iff] at h
  · intro z
    obtain ⟨n, hn, _⟩ := unique_translate_cube z
    refine ⟨(-n, ⟨latticeEmbedding n + z, hn⟩), ?_⟩
    change latticeEmbedding (-n) + (latticeEmbedding n + z) = z
    rw [map_neg, neg_add_cancel_left]

theorem blochCellAddition_measurable : Measurable blochCellAddition :=
  ((measurable_of_countable latticeEmbedding).comp measurable_fst).add
    (measurable_subtype_coe.comp measurable_snd)

private def indexEquivUnitLattice : Index ≃ UnitTranslationLattice :=
  Equiv.ofBijective (fun n => ⟨latticeEmbedding n, n, rfl⟩)
    ⟨fun _ _ h => latticeEmbedding_injective (congrArg Subtype.val h), fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩

/-- Counting measure on lattice indices times Lebesgue measure on the
fundamental cell pushes forward to physical Lebesgue measure. -/
theorem blochCellAddition_measurePreserving :
    MeasurePreserving blochCellAddition ((Measure.count : Measure Index).prod blochCellMeasure) volume := by
  refine ⟨blochCellAddition_measurable, ?_⟩
  apply Measure.ext_of_lintegral _
  intro f hf
  rw [lintegral_map hf blochCellAddition_measurable,
    lintegral_prod (fun p => f (blochCellAddition p)) (hf.comp blochCellAddition_measurable).aemeasurable,
    lintegral_count]
  have hs (n : Index) : (∫⁻ y : BlochCellPoint, f (blochCellAddition (n,y)) ∂blochCellMeasure) =
      ∫⁻ x in halfOpenUnitCube, f (latticeEmbedding n + x) :=
    lintegral_subtype_comap measurableSet_halfOpenUnitCube (fun x => f (latticeEmbedding n + x))
  simp_rw [hs]
  rw [unitCube_fundamentalDomain.lintegral_eq_tsum'' f]
  exact indexEquivUnitLattice.tsum_eq (fun g : UnitTranslationLattice =>
    ∫⁻ x in halfOpenUnitCube, f (g +ᵥ x))

end PeriodicAcoustic
