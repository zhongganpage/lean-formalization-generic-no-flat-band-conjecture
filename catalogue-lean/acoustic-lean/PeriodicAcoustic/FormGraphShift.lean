import PeriodicAcoustic.FormHilbert

/-! Fixed-domain coordinates for the form pencil. The value remains fixed
while the shifted gradient changes by a constant times the value. -/

noncomputable section

open UnitAddTorus

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private def shearAmbient (k l : Phase) : formGraph k →L[ℂ] FormAmbient :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (Fin 3) => CellL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun t : Option (Fin 3) =>
      t.elim (formGraphValue k) (fun j =>
        formGraphGrad k j + ((l j - k j : ℝ) : ℂ) • formGraphValue k)))

private theorem shearAmbient_val (k l : Phase) (u : formGraph k) :
    shearAmbient k l u none = u.1 none := rfl

private theorem shearAmbient_grad (k l : Phase) (u : formGraph k) (j : Fin 3) :
    shearAmbient k l u (some j) = u.1 (some j) + ((l j - k j : ℝ) : ℂ) • u.1 none := rfl

private def shearMap (k l : Phase) : formGraph k →L[ℂ] formGraph l :=
  (shearAmbient k l).codRestrict (formGraph l) (by
    intro u
    apply (mem_formGraph l _).mpr
    intro j n
    rw [shearAmbient_val, shearAmbient_grad, ← coefficientCLM_apply, ← coefficientCLM_apply]
    rw [map_add, map_smul, coefficientCLM_apply, coefficientCLM_apply,
      (mem_formGraph k _).mp u.property j n]
    simp only [smul_eq_mul, momentum, Complex.ofReal_sub, Complex.ofReal_add]
    ring)

private theorem shearMap_val (k l : Phase) (u : formGraph k) :
    (shearMap k l u).1 none = u.1 none := shearAmbient_val k l u

private theorem shearMap_grad (k l : Phase) (u : formGraph k) (j : Fin 3) :
    (shearMap k l u).1 (some j) = u.1 (some j) + ((l j - k j : ℝ) : ℂ) • u.1 none :=
  shearAmbient_grad k l u j

private theorem shearMap_inverse (k l : Phase) :
    Function.LeftInverse (shearMap l k) (shearMap k l) := by
  intro u
  apply Subtype.ext
  ext1 t
  cases t with
  | none => simp only [shearMap_val]
  | some j =>
    simp only [shearMap_grad, shearMap_val]
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add, sub_add_sub_cancel, sub_self,
      Complex.ofReal_zero, zero_smul, add_zero]

/-- Bounded change of the graph coordinate from phase k to phase l. -/
def formGraphShift (k l : Phase) : formGraph k ≃L[ℂ] formGraph l :=
  ContinuousLinearEquiv.equivOfInverse (shearMap k l) (shearMap l k)
    (shearMap_inverse k l) (shearMap_inverse l k)

private theorem shift_apply (k l : Phase) (u : formGraph k) :
    formGraphShift k l u = shearMap k l u :=
  ContinuousLinearEquiv.equivOfInverse_apply _ _ _ _ _

private theorem value_apply (k : Phase) (u : formGraph k) :
    formGraphValue k u = u.1 none := rfl

private theorem grad_apply (k : Phase) (u : formGraph k) (j : Fin 3) :
    formGraphGrad k j u = u.1 (some j) := rfl

@[simp] theorem formGraphValue_shift (k l : Phase) (u : formGraph k) :
    formGraphValue l (formGraphShift k l u) = formGraphValue k u := by
  rw [shift_apply, value_apply, value_apply, shearMap_val]

@[simp] theorem formGraphGrad_shift (k l : Phase) (u : formGraph k) (j : Fin 3) :
    formGraphGrad l j (formGraphShift k l u) =
      formGraphGrad k j u + ((l j - k j : ℝ) : ℂ) • formGraphValue k u := by
  rw [shift_apply, grad_apply, grad_apply, value_apply, shearMap_grad]

@[simp] theorem formGraphShift_symm (k l : Phase) :
    (formGraphShift k l).symm = formGraphShift l k := rfl

private def exteriorShearMap (k l : Phase) (S : Finset Index) :
    exteriorGraph k S →L[ℂ] exteriorGraph l S :=
  ((formGraphShift k l).toContinuousLinearMap.comp (exteriorGraph k S).subtypeL).codRestrict
    (exteriorGraph l S) (fun u => (mem_exteriorGraph l S _).mpr
      ((mem_exteriorGraph k S _).mp u.property))

/-- The shear also acts on any fixed exterior subspace, since its defining
conditions involve only the Fourier coefficients of the value. -/
def exteriorGraphShift (k l : Phase) (S : Finset Index) :
    exteriorGraph k S ≃L[ℂ] exteriorGraph l S :=
  ContinuousLinearEquiv.equivOfInverse (exteriorShearMap k l S) (exteriorShearMap l k S)
    (fun u => Subtype.ext (shearMap_inverse k l u.1))
    (fun u => Subtype.ext (shearMap_inverse l k u.1))

@[simp] theorem exteriorGraphShift_coe (k l : Phase) (S : Finset Index)
    (u : exteriorGraph k S) :
    (exteriorGraphShift k l S u).1 = formGraphShift k l u.1 := rfl

@[simp] theorem exteriorGraphShift_symm (k l : Phase) (S : Finset Index) :
    (exteriorGraphShift k l S).symm = exteriorGraphShift l k S := rfl

end PeriodicAcoustic
