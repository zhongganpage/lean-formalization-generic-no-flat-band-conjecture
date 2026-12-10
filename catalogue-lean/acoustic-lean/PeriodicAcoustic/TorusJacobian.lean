import PeriodicAcoustic.SmoothPeriodicScalar
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! Jacobian substitution on the unit torus by tiling with the image of
the half-open fundamental cube of an equivariant lift. -/

noncomputable section

open MeasureTheory Set UnitAddTorus
open scoped Pointwise ENNReal

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def latticeEmbedding : Index →+ Phase where
  toFun n := fun i => (n i : ℝ)
  map_zero' := by funext i; simp
  map_add' n m := by funext i; simp

abbrev UnitTranslationLattice := latticeEmbedding.range

private instance latticeCountable : Countable UnitTranslationLattice :=
  (Set.countable_range latticeEmbedding).to_subtype

/-- Half-open choice matching the normalization of Haar integration in
mathlib's `UnitAddTorus.integral_preimage`. -/
def halfOpenUnitCube : Set Phase := {x | ∀ i, x i ∈ Ioc 0 1}

theorem measurableSet_halfOpenUnitCube : MeasurableSet halfOpenUnitCube := by
  exact MeasurableSet.univ_pi' fun _ => measurableSet_Ioc

theorem unique_translate_cube (x : Phase) :
    ∃! n : Index, latticeEmbedding n + x ∈ halfOpenUnitCube := by
  have he (i : Fin 3) : ∃! m : ℤ, (m : ℝ) + x i ∈ Ioc (0 : ℝ) 1 := by
    simpa [add_comm (x i)] using existsUnique_add_zsmul_mem_Ioc (show (0:ℝ) < 1 by norm_num) (x i) 0
  choose n hn hu using he
  refine ⟨n, hn, fun g hg => funext fun i => hu i (g i) (hg i)⟩

private theorem unique_lattice_translate_cube (x : Phase) :
    ∃! g : UnitTranslationLattice, g +ᵥ x ∈ halfOpenUnitCube := by
  obtain ⟨n,hn,hu⟩ := unique_translate_cube x
  refine ⟨⟨latticeEmbedding n,n,rfl⟩,hn,?_⟩
  rintro ⟨g, m, rfl⟩ hg
  exact Subtype.ext (congrArg latticeEmbedding (hu m hg))

theorem unitCube_fundamentalDomain :
    IsAddFundamentalDomain UnitTranslationLattice halfOpenUnitCube (volume : Measure Phase) :=
  IsAddFundamentalDomain.mk' measurableSet_halfOpenUnitCube.nullMeasurableSet unique_lattice_translate_cube

def LatticeEquivariant (Φ : Phase → Phase) : Prop :=
  ∀ n x, Φ (latticeEmbedding n + x) = latticeEmbedding n + Φ x

/-- Any continuous bijective equivariant lift carries the standard cube
to another measurable fundamental domain, including its boundary convention. -/
theorem deformedCube_fundamentalDomain (Φ : Phase → Phase) (hΦ : Function.Bijective Φ)
    (hc : Continuous Φ) (heq : LatticeEquivariant Φ) :
    IsAddFundamentalDomain UnitTranslationLattice (Φ '' halfOpenUnitCube) (volume : Measure Phase) := by
  apply IsAddFundamentalDomain.mk'
    ((measurableSet_halfOpenUnitCube.image_of_continuousOn_injOn hc.continuousOn hΦ.1.injOn).nullMeasurableSet)
  intro y
  obtain ⟨x,rfl⟩ := hΦ.2 y
  have htransport (g : UnitTranslationLattice) :
      g +ᵥ Φ x ∈ Φ '' halfOpenUnitCube ↔ g +ᵥ x ∈ halfOpenUnitCube := by
    obtain ⟨g,n,rfl⟩ := g
    change latticeEmbedding n + Φ x ∈ Φ '' halfOpenUnitCube ↔ latticeEmbedding n + x ∈ halfOpenUnitCube
    rw [← heq n x, hΦ.1.mem_set_image]
  obtain ⟨g,hg,hu⟩ := unique_lattice_translate_cube x
  exact ⟨g,(htransport g).mpr hg,fun z hz => hu z ((htransport z).mp hz)⟩

private theorem projection_lattice_translate (g : UnitTranslationLattice) (x : Phase) :
    torusProjection (g +ᵥ x) = torusProjection x := by
  obtain ⟨g,n,rfl⟩ := g
  funext i
  change (((n i : ℝ) + x i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
  rw [AddCircle.coe_add]
  have hz : ((n i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n i, by simp⟩
  rw [hz,zero_add]

private theorem integral_cube (g : Cell → ℂ) :
    ∫ x, g x = ∫ y in halfOpenUnitCube, g (torusProjection y) := by
  change (∫ x, g x) = ∫ y in {x : Phase | ∀ i, x i ∈ Ioc 0 1}, g (fun i => (y i : UnitAddCircle))
  convert! UnitAddTorus.integral_preimage g (0 : Phase) using 1
  simp only [Pi.zero_apply, zero_add]

/-- Bochner substitution on the physical torus. The forward chart is the
descent of an equivariant lift with derivative L. The scalar Jacobian is
its descended absolute determinant. -/
theorem torus_integral_substitution (Φ : Phase → Phase) (hΦ : Function.Bijective Φ)
    (heq : LatticeEquivariant Φ) (L : Phase → Phase →L[ℝ] Phase) (hd : ∀ x, HasFDerivAt Φ (L x) x)
    (F : Cell → Cell) (J : Cell → ℝ)
    (hF : ∀ x, torusProjection (Φ x) = F (torusProjection x))
    (hJ : ∀ x, |(L x).det| = J (torusProjection x)) (g : Cell → ℂ) :
    (∫ y, g y) = ∫ x, (J x : ℂ) * g (F x) := by
  have hc : Continuous Φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  calc
    (∫ y, g y) = ∫ x in halfOpenUnitCube, g (torusProjection x) := integral_cube _
    _ = ∫ y in Φ '' halfOpenUnitCube, g (torusProjection y) :=
      unitCube_fundamentalDomain.setIntegral_eq (deformedCube_fundamentalDomain Φ hΦ hc heq)
        (fun z x => congrArg g (projection_lattice_translate z x))
    _ = ∫ x in halfOpenUnitCube, |(L x).det| • g (torusProjection (Φ x)) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_halfOpenUnitCube
        (fun x _ => (hd x).hasFDerivWithinAt) hΦ.1.injOn (fun y => g (torusProjection y))
    _ = ∫ x, (J x : ℂ) * g (F x) := by
      rw [integral_cube (fun x => (J x : ℂ) * g (F x))]
      simp only [hF,hJ,Complex.real_smul]

end PeriodicAcoustic
