import PeriodicAcoustic.FormHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The orthogonal low/exterior splitting in the graph norm. Fourier
coefficients on S identify the low component with exactly |S| complex scalars. -/

noncomputable section

open UnitAddTorus
open scoped InnerProductSpace

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

abbrev lowGraph (k : Phase) (S : Finset Index) := (exteriorGraph k S)ᗮ

/-- All retained value coefficients, as one continuous linear map. -/
def graphCoefficients (k : Phase) (S : Finset Index) : formGraph k →L[ℂ] (S → ℂ) :=
  ContinuousLinearMap.pi fun n : S => (coefficientCLM n.val).comp (formGraphValue k)

@[simp] theorem graphCoefficients_apply (k : Phase) (S : Finset Index) (v : formGraph k) (n : S) :
    graphCoefficients k S v n = mFourierCoeff (formGraphEquiv k v).val n.val :=
  coefficientCLM_apply _ _

theorem mem_exteriorGraph_iff_graphCoefficients_zero (k : Phase) (S : Finset Index) (v : formGraph k) :
    v ∈ exteriorGraph k S ↔ graphCoefficients k S v = 0 := by
  rw [mem_exteriorGraph]
  constructor
  · intro h
    funext n
    simpa only [graphCoefficients_apply, Pi.zero_apply] using h n.val n.property
  · intro h n hn
    simpa only [graphCoefficients_apply, Pi.zero_apply] using congrFun h ⟨n, hn⟩

/-- Any prescribed finite list occurs as the low coefficients of an element
of the graph, by synthesizing a finite Fourier polynomial and its gradients. -/
theorem graphCoefficients_surjective (k : Phase) (S : Finset Index) :
    Function.Surjective (graphCoefficients k S) := by
  classical
  intro z
  let d (n : Index) := if h : n ∈ S then z ⟨n, h⟩ else 0
  let u : FormVector k := {
    val := fourierPolynomial S d
    grad := fun j => fourierPolynomial S (fun n => (momentum k n j : ℂ) * d n)
    grad_coeff := fun j n => by
      by_cases h : n ∈ S <;> simp [fourierCoeff_polynomial, h] }
  refine ⟨(formGraphEquiv k).symm u, funext (fun n => ?_)⟩
  rw [graphCoefficients_apply, Equiv.apply_symm_apply]
  change mFourierCoeff (fourierPolynomial S d) n.val = z n
  simp [fourierCoeff_polynomial, d, n.property]

/-- Addition of the two orthogonal components, in the order low/exterior. -/
def formGraphSplit (k : Phase) (S : Finset Index) :
    (lowGraph k S × exteriorGraph k S) ≃L[ℂ] formGraph k :=
  (lowGraph k S).prodEquivOfIsTopCompl (exteriorGraph k S) (exteriorGraph k S).isTopCompl_orthogonal.symm

@[simp] theorem formGraphSplit_apply (k : Phase) (S : Finset Index)
    (p : lowGraph k S × exteriorGraph k S) :
    formGraphSplit k S p = (p.1 : formGraph k) + p.2 := rfl

@[simp] theorem formGraphSplit_symm_fst (k : Phase) (S : Finset Index) (v : formGraph k) :
    ((formGraphSplit k S).symm v).1 = (lowGraph k S).orthogonalProjectionOnto v := by
  obtain ⟨⟨l, h⟩, rfl⟩ := (formGraphSplit k S).surjective v
  have hz : (lowGraph k S).orthogonalProjectionOnto (h : formGraph k) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((exteriorGraph k S).le_orthogonal_orthogonal h.property)
  calc
    _ = l := congrArg Prod.fst ((formGraphSplit k S).symm_apply_apply (l, h))
    _ = _ := by
      change l = (lowGraph k S).orthogonalProjectionOnto ((l : formGraph k) + h)
      rw [map_add, hz, add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

@[simp] theorem formGraphSplit_symm_snd (k : Phase) (S : Finset Index) (v : formGraph k) :
    ((formGraphSplit k S).symm v).2 = (exteriorGraph k S).orthogonalProjectionOnto v := by
  obtain ⟨⟨l, h⟩, rfl⟩ := (formGraphSplit k S).surjective v
  have hz : (exteriorGraph k S).orthogonalProjectionOnto (l : formGraph k) = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal l.property
  calc
    _ = h := congrArg Prod.snd ((formGraphSplit k S).symm_apply_apply (l, h))
    _ = _ := by
      change h = (exteriorGraph k S).orthogonalProjectionOnto ((l : formGraph k) + h)
      rw [map_add, hz, zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Inverse coordinates are the two orthogonal projections in the graph norm. -/
@[simp] theorem formGraphSplit_symm_apply (k : Phase) (S : Finset Index) (v : formGraph k) :
    (formGraphSplit k S).symm v =
      ((lowGraph k S).orthogonalProjectionOnto v, (exteriorGraph k S).orthogonalProjectionOnto v) :=
  Prod.ext (formGraphSplit_symm_fst k S v) (formGraphSplit_symm_snd k S v)

def lowGraphCoordinates (k : Phase) (S : Finset Index) : lowGraph k S →L[ℂ] (S → ℂ) :=
  (graphCoefficients k S).comp (lowGraph k S).subtypeL

theorem lowGraphCoordinates_injective (k : Phase) (S : Finset Index) :
    Function.Injective (lowGraphCoordinates k S) := by
  intro v w h
  have hzero : graphCoefficients k S ((v - w : lowGraph k S) : formGraph k) = 0 := by
    change graphCoefficients k S ((v : formGraph k) - w) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Submodule.disjoint_def.mp (exteriorGraph k S).orthogonal_disjoint _
    ((mem_exteriorGraph_iff_graphCoefficients_zero k S _).mpr hzero) (v-w).property

instance (k : Phase) (S : Finset Index) : FiniteDimensional ℂ (lowGraph k S) :=
  FiniteDimensional.of_injective (lowGraphCoordinates k S).toLinearMap (lowGraphCoordinates_injective k S)

theorem lowGraphCoordinates_surjective (k : Phase) (S : Finset Index) :
    Function.Surjective (lowGraphCoordinates k S) := by
  intro z
  obtain ⟨v, hv⟩ := graphCoefficients_surjective k S z
  obtain ⟨⟨x, y⟩, hxy⟩ := (formGraphSplit k S).surjective v
  refine ⟨x, ?_⟩
  have hy := (mem_exteriorGraph_iff_graphCoefficients_zero k S y).mp y.property
  rw [← hxy, formGraphSplit_apply, map_add, hy, add_zero] at hv
  exact hv

/-- Coordinates on the low graph space are exactly the retained Fourier
coefficients. In particular, there is no loss of rank in the complement. -/
def lowGraphCoordinateEquiv (k : Phase) (S : Finset Index) : lowGraph k S ≃L[ℂ] (S → ℂ) :=
  (LinearEquiv.ofBijective (lowGraphCoordinates k S).toLinearMap
    ⟨lowGraphCoordinates_injective k S, lowGraphCoordinates_surjective k S⟩).toContinuousLinearEquiv

theorem lowGraph_finrank (k : Phase) (S : Finset Index) :
    Module.finrank ℂ (lowGraph k S) = S.card := by
  rw [(lowGraphCoordinateEquiv k S).toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

end PeriodicAcoustic
