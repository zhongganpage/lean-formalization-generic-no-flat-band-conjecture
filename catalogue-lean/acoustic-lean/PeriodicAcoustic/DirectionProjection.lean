import PeriodicAcoustic.FormHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Integer-direction Fourier sectors on the original torus. No change of
lattice coordinates is needed and the label need not be primitive. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

/-- Integer label of the plane perpendicular to d containing n. -/
def modeMark (d n : Index) : ℤ := ∑ j, d j * n j

theorem modeMark_add (d m n : Index) : modeMark d (m+n) = modeMark d m + modeMark d n := by
  simp [modeMark, mul_add, Finset.sum_add_distrib]

theorem modeMark_neg (d n : Index) : modeMark d (-n) = -modeMark d n := by simp [modeMark]

theorem modeMark_sub (d m n : Index) : modeMark d (m-n) = modeMark d m - modeMark d n := by
  rw [sub_eq_add_neg, modeMark_add, modeMark_neg, sub_eq_add_neg]

private def sector (p : Index → ℤ) (r : ℤ) : Submodule ℂ CellL2 :=
  ⨅ n, ⨅ (_ : p n ≠ r), (coefficientCLM n).ker

private theorem sector_mem (p : Index → ℤ) (r : ℤ) (f : CellL2) :
    f ∈ sector p r ↔ ∀ n, p n ≠ r → mFourierCoeff f n = 0 := by
  simp [sector, LinearMap.mem_ker]

private instance sectorComplete (p : Index → ℤ) (r : ℤ) : CompleteSpace (sector p r) := by
  have hc : IsClosed (sector p r : Set CellL2) := by
    simp only [sector, Submodule.coe_iInf]
    exact isClosed_iInter fun n => isClosed_iInter fun _ => (coefficientCLM n).isClosed_ker
  exact hc.completeSpace_coe

/-- Orthogonal projection onto the level set of an arbitrary integer Fourier label. -/
def labelL2Projection (p : Index → ℤ) (r : ℤ) : CellL2 →L[ℂ] CellL2 :=
  (sector p r).starProjection

theorem labelL2Projection_coeff (p : Index → ℤ) (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (labelL2Projection p r f) n = if p n = r then mFourierCoeff f n else 0 := by
  by_cases hn : p n = r
  · rw [ite_eq_left hn]
    have hmem : mFourierBasis (d := Fin 3) n ∈ sector p r := by
      apply (sector_mem p r _).mpr
      intro m hm
      have hmn : m ≠ n := fun h => hm (h ▸ hn)
      rw [← mFourierBasis_repr, HilbertBasis.repr_self]
      simp [lp.single_apply, Pi.single_eq_of_ne hmn]
    simp only [← mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    change inner ℂ (mFourierBasis n) ((sector p r).starProjection f) = _
    rw [← (sector p r).inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hmem]
  · rw [ite_eq_right hn]
    exact (sector_mem p r _).mp ((sector p r).orthogonalProjectionOnto f).property n hn

abbrev directionL2Projection (d : Index) := labelL2Projection (modeMark d)

theorem directionL2Projection_coeff (d : Index) (r : ℤ) (f : CellL2) (n : Index) :
    mFourierCoeff (directionL2Projection d r f) n =
      if modeMark d n = r then mFourierCoeff f n else 0 := labelL2Projection_coeff _ _ _ _

theorem directionL2Projection_inner (d : Index) (r : ℤ) (f g : CellL2) :
    inner ℂ (directionL2Projection d r f) g = inner ℂ f (directionL2Projection d r g) :=
  (sector (modeMark d) r).inner_starProjection_left_eq_right f g

private def directionAmbient (k : Phase) (d : Index) (r : ℤ) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      (directionL2Projection d r).comp ((PiLp.proj 2 _ t).comp (formGraph k).subtypeL)))

private theorem directionAmbient_apply (k : Phase) (d : Index) (r : ℤ) (u : formGraph k)
    (t : Option (Fin 3)) : directionAmbient k d r u t = directionL2Projection d r (u.1 t) := rfl

def directionProjectionAt (k : Phase) (d : Index) (r : ℤ) : formGraph k →L[ℂ] formGraph k :=
  (directionAmbient k d r).codRestrict (formGraph k) (fun u => (mem_formGraph k _).mpr (by
    intro j n
    simp only [directionAmbient_apply, directionL2Projection_coeff]
    by_cases h : modeMark d n = r <;> simp [h, (mem_formGraph k _).mp u.property j n]))

abbrev directionProjection (d : Index) (r : ℤ) := directionProjectionAt 0 d r

theorem directionProjection_value (k : Phase) (d : Index) (r : ℤ) (u : formGraph k) :
    formGraphValue k (directionProjectionAt k d r u) = directionL2Projection d r (formGraphValue k u) :=
  directionAmbient_apply k d r u none

theorem directionProjection_grad (k : Phase) (d : Index) (r : ℤ) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j (directionProjectionAt k d r u) = directionL2Projection d r (formGraphGrad k j u) :=
  directionAmbient_apply k d r u (some j)

theorem directionProjection_value_coeff (k : Phase) (d : Index) (r : ℤ) (u : formGraph k) (n : Index) :
    mFourierCoeff (formGraphValue k (directionProjectionAt k d r u)) n =
      if modeMark d n = r then mFourierCoeff (formGraphValue k u) n else 0 := by
  rw [directionProjection_value, directionL2Projection_coeff]

theorem directionProjection_grad_coeff (k : Phase) (d : Index) (r : ℤ)
    (u : formGraph k) (j : Fin 3) (n : Index) :
    mFourierCoeff (formGraphGrad k j (directionProjectionAt k d r u)) n =
      if modeMark d n = r then mFourierCoeff (formGraphGrad k j u) n else 0 := by
  rw [directionProjection_grad, directionL2Projection_coeff]

theorem directionProjection_support_of_fixed (k : Phase) (d : Index) (r : ℤ) (u : formGraph k)
    (hu : directionProjectionAt k d r u = u) (n : Index) (hn : modeMark d n ≠ r) :
    mFourierCoeff (formGraphValue k u) n = 0 := by
  simpa only [hu, ite_eq_right hn] using directionProjection_value_coeff k d r u n

private theorem dirCoord (k : Phase) (d : Index) (r : ℤ) (u : formGraph k) (t : Option (Fin 3)) :
    (directionProjectionAt k d r u).1 t = directionL2Projection d r (u.1 t) :=
  directionAmbient_apply k d r u t

theorem directionProjection_inner (k : Phase) (d : Index) (r : ℤ) (u v : formGraph k) :
    inner ℂ (directionProjectionAt k d r u) v = inner ℂ u (directionProjectionAt k d r v) := by
  change inner ℂ (directionProjectionAt k d r u).1 v.1 = inner ℂ u.1 (directionProjectionAt k d r v).1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [dirCoord, dirCoord, directionL2Projection_inner]

theorem directionProjection_idempotent (k : Phase) (d : Index) (r : ℤ) (u : formGraph k) :
    directionProjectionAt k d r (directionProjectionAt k d r u) = directionProjectionAt k d r u := by
  apply Subtype.ext
  ext1 t
  simp only [dirCoord, directionL2Projection, labelL2Projection]
  apply Submodule.starProjection_eq_self_iff.mpr
  exact ((sector (modeMark d) r).orthogonalProjectionOnto (u.1 t)).property

theorem exists_directionProjection_value_ne_zero (k : Phase) (d : Index) (u : formGraph k) (hu : u ≠ 0) :
    ∃ r : ℤ, formGraphValue k (directionProjectionAt k d r u) ≠ 0 := by
  by_contra! hall
  have hz (n : Index) : mFourierCoeff (formGraphValue k u) n = 0 := by
    have h := directionProjection_value_coeff k d (modeMark d n) u n
    simp only [hall, ← coefficientCLM_apply n (0 : CellL2), map_zero, ite_true] at h
    exact h.symm
  apply hu
  apply Subtype.ext
  ext1 t
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  change mFourierBasis.repr (u.1 t) n = mFourierBasis.repr 0 n
  rw [mFourierBasis_repr, map_zero]
  cases t with
  | none => exact hz n
  | some j =>
    rw [(mem_formGraph k _).mp u.property j n]
    change _ * mFourierCoeff (formGraphValue k u) n = 0
    rw [hz, mul_zero]

end PeriodicAcoustic
