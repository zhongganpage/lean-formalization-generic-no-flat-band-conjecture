import PeriodicAcoustic.Class41EnergyWeakOptical
import PeriodicAcoustic.Class38LayeredFirstChannelShell

/-! The coordinate relabeling that puts the varying layered coordinate
first for the marked axial optical change. The isometry respects the
full Fourier form graph. -/

noncomputable section

open Filter MeasureTheory UnitAddTorus
open scoped BigOperators InnerProductSpace

namespace PeriodicAcoustic.Class41

open Class37 Class38 Class43

attribute [local instance] circleHaarMeasureSpace
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Exchange the old axial and last transverse marking. -/
def swapAxialLast {X : Type*} (u : Fin 3 → X) : Fin 3 → X :=
  u ∘ swap02

@[simp] theorem swapAxialLast_zero {X : Type*} (u : Fin 3 → X) :
    swapAxialLast u 0 = u 2 := by simp [swapAxialLast,swap02]
@[simp] theorem swapAxialLast_one {X : Type*} (u : Fin 3 → X) :
    swapAxialLast u 1 = u 1 := by simp [swapAxialLast,swap02,Equiv.swap_apply_of_ne_of_ne]
@[simp] theorem swapAxialLast_two {X : Type*} (u : Fin 3 → X) :
    swapAxialLast u 2 = u 0 := by simp [swapAxialLast,swap02]

private theorem swap02_involutive (i : Fin 3) : swap02 (swap02 i) = i := by
  fin_cases i <;> decide

@[simp] theorem swapAxialLast_swapAxialLast {X : Type*} (u : Fin 3 → X) :
    swapAxialLast (swapAxialLast u) = u := by
  funext i
  exact congrArg u (swap02_involutive i)

private def swapCell : Cell ≃ᵐ Cell :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => UnitAddCircle) swap02.symm

private theorem swapCell_eq (x : Cell) : swapCell x = swapAxialLast x := by
  funext i
  simp [swapCell,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,swapAxialLast]

private theorem swapCell_preserving :
    MeasurePreserving swapCell (volume : Measure Cell) (volume : Measure Cell) :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => UnitAddCircle) swap02.symm

/-- Relabeling the cell coordinates is unitary in the ordinary mass. -/
def swapAxialLastL2 : CellL2 →ₗᵢ[ℂ] CellL2 :=
  Lp.compMeasurePreservingₗᵢ ℂ swapCell swapCell_preserving

private theorem swapAxialLastL2_ae (u : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), swapAxialLastL2 u x = u (swapCell x) :=
  Lp.coeFn_compMeasurePreserving u swapCell_preserving

private theorem swapAxialLastL2_basis (n : Index) :
    swapAxialLastL2 (mFourierBasis n) = mFourierBasis (swapAxialLast n) := by
  apply Lp.ext
  filter_upwards [swapAxialLastL2_ae (mFourierBasis n),
    swapCell_preserving.quasiMeasurePreserving.ae (coeFn_mFourierLp (d := Fin 3) 2 n),
    coeFn_mFourierLp (d := Fin 3) 2 (swapAxialLast n)] with x hx hu hv
  rw [hx,coe_mFourierBasis,hu,hv,swapCell_eq]
  simp only [mFourier,ContinuousMap.coe_mk,Fin.prod_univ_three,swapAxialLast_zero,
    swapAxialLast_one,swapAxialLast_two]
  ring

theorem swapAxialLastL2_coeff (u : CellL2) (n : Index) :
    mFourierCoeff (swapAxialLastL2 u) n = mFourierCoeff u (swapAxialLast n) := by
  have h := swapAxialLastL2.inner_map_map (mFourierBasis (swapAxialLast n)) u
  rw [swapAxialLastL2_basis,swapAxialLast_swapAxialLast] at h
  simpa only [← HilbertBasis.repr_apply_apply,mFourierBasis_repr] using h

@[simp] theorem swapAxialLastL2_swapAxialLastL2 (u : CellL2) :
    swapAxialLastL2 (swapAxialLastL2 u) = u := by
  apply mFourierBasis.repr.injective
  apply lp.ext
  funext n
  simp only [mFourierBasis_repr,swapAxialLastL2_coeff,swapAxialLast_swapAxialLast]

/-- Transport the value and shifted derivatives together. The
componentwise phase premise allows the same API for both directions. -/
def swapAxialLastForm {k k' : Phase} (hk : k = swapAxialLast k') (u : FormVector k') :
    FormVector k where
  val := swapAxialLastL2 u.val
  grad := fun i => swapAxialLastL2 (u.grad (swap02 i))
  grad_coeff := by
    intro i n
    rw [swapAxialLastL2_coeff,u.grad_coeff,swapAxialLastL2_coeff,hk]
    simp only [momentum,swapAxialLast,Function.comp_apply,swap02_involutive]

theorem swapAxialLastForm_weakForm (A : Field) {k k' : Phase}
    (hk : k = swapAxialLast k') (v u : FormVector k') :
    weakForm (fun x i j => A (swapAxialLast x) (swap02 i) (swap02 j))
      (swapAxialLastForm hk v) (swapAxialLastForm hk u) = weakForm A v u := by
  unfold weakForm
  conv_rhs => rw [← swapCell_preserving.integral_comp swapCell.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => swapAxialLastL2_ae (v.grad (swap02 i))),
    ae_all_iff.mpr (fun i => swapAxialLastL2_ae (u.grad (swap02 i)))] with x hv hu
  have hv' (i : Fin 3) : (swapAxialLastForm hk v).grad i x = v.grad (swap02 i) (swapCell x) := hv i
  have hu' (i : Fin 3) : (swapAxialLastForm hk u).grad i x = u.grad (swap02 i) (swapCell x) := hu i
  simp only [pairing,hv',hu',← swapCell_eq]
  let g (i j : Fin 3) := (A (swapCell x) i j : ℂ)*inner ℂ (v.grad i (swapCell x)) (u.grad j (swapCell x))
  change (∑ i, ∑ j, g (swap02 i) (swap02 j)) = ∑ i, ∑ j, g i j
  calc
    _ = ∑ i, ∑ j, g (swap02 i) j :=
      Finset.sum_congr rfl (fun i _ => Equiv.sum_comp swap02 (g (swap02 i)))
    _ = _ := Equiv.sum_comp swap02 (fun i => ∑ j, g i j)

/-- Coordinate exchange transports bounded scalar multiplication with its value. -/
theorem swapAxialLastL2_potential (V : Cell → ℝ) (hV : BoundedPotential V)
    (hW : BoundedPotential (V ∘ swapAxialLast)) (u : CellL2) :
    swapAxialLastL2 (potentialOperator V hV u) =
      potentialOperator (V ∘ swapAxialLast) hW (swapAxialLastL2 u) := by
  apply Lp.ext
  filter_upwards [swapAxialLastL2_ae u,swapAxialLastL2_ae (potentialOperator V hV u),
    potentialOperator_ae (V ∘ swapAxialLast) hW (swapAxialLastL2 u),
    swapCell_preserving.quasiMeasurePreserving.ae (potentialOperator_ae V hV u)] with x hu hx hy hz
  rw [hx,hy,hu,hz,Function.comp_apply,swapCell_eq]

/-- The shifted weak equation is covariant under the transposition of
the first and last coordinates, including a bounded scalar potential. -/
theorem presentWithPotential_swapAxialLast (A : Field)
    (V : Cell → ℝ) (hV : BoundedPotential V) (hW : BoundedPotential (V ∘ swapAxialLast))
    (k : Phase) (E : ℝ) :
    PresentWithPotential A (potentialOperator V hV) k E →
      PresentWithPotential (fun x i j => A (swapAxialLast x) (swap02 i) (swap02 j))
        (potentialOperator (V ∘ swapAxialLast) hW) (swapAxialLast k) E := by
  rintro ⟨u,hu,hEq⟩
  let U := swapAxialLastForm rfl u
  refine ⟨U,?_ ,fun v => ?_⟩
  · exact fun h => hu (swapAxialLastL2.injective (h.trans swapAxialLastL2.map_zero.symm))
  · let v' : FormVector k := swapAxialLastForm (swapAxialLast_swapAxialLast k).symm v
    have hv : v = swapAxialLastForm rfl v' :=
      FormVector.val_injective _ (by exact (swapAxialLastL2_swapAxialLastL2 v.val).symm)
    rw [hv]
    change weakForm _ (swapAxialLastForm rfl v') (swapAxialLastForm rfl u) +
      inner ℂ (swapAxialLastL2 v'.val)
        (potentialOperator (V ∘ swapAxialLast) hW (swapAxialLastL2 u.val)) =
      (E : ℂ)*inner ℂ (swapAxialLastL2 v'.val) (swapAxialLastL2 u.val)
    rw [swapAxialLastForm_weakForm A,← swapAxialLastL2_potential V hV hW,
      swapAxialLastL2.inner_map_map,swapAxialLastL2.inner_map_map]
    exact hEq v'

/-- Specialization of the relabeling to a last-coordinate circle
operator padded in the other two coordinates. -/
theorem presentWithPotential_swapAxialLast_rankOne
    (a V : Cell → ℝ) (hV : BoundedPotential V)
    (hW : BoundedPotential (V ∘ swapAxialLast)) (k : Phase) (E : ℝ) :
    PresentWithPotential (fun x i j => if i = 2 ∧ j = 2 then a x else 0)
      (potentialOperator V hV) k E →
    PresentWithPotential (rankOneAxialField (a ∘ swapAxialLast))
      (potentialOperator (V ∘ swapAxialLast) hW) (swapAxialLast k) E := by
  intro h
  have hSwap := presentWithPotential_swapAxialLast _ V hV hW k E h
  have he (i : Fin 3) : swap02 i = 2 ↔ i = 0 := by fin_cases i <;> decide
  have hField :
      (fun x i j => if swap02 i = 2 ∧ swap02 j = 2 then a (swapAxialLast x) else 0) =
        rankOneAxialField (a ∘ swapAxialLast) := by
    funext x i j
    simp only [rankOneAxialField,he,Function.comp_apply]
  rwa [hField] at hSwap

end PeriodicAcoustic.Class41
