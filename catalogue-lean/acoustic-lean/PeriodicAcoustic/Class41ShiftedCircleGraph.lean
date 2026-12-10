import PeriodicAcoustic.Class37LayeredChannelRestriction
import PeriodicAcoustic.Class41VariationalCount

/-! The actual one-dimensional shifted circle graph, with a constant
kinetic coefficient after the fixed optical chart. The potential has
an affine channel parameter. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PeriodicAcoustic.Class41

open Class37

attribute [local instance] circleHaarMeasureSpace

/-- The second component is shifted momentum in the exact Fourier
graph, and the first component is the physical value. -/
def ShiftedCircleGraph (β : ℝ) : Submodule ℂ (LayeredCircleL2 × LayeredCircleL2) where
  carrier := {u | ∀ n : ℤ, fourierBasis.repr u.2 n =
    ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierBasis.repr u.1 n}
  zero_mem' := by
    intro n
    simp only [Prod.snd_zero,Prod.fst_zero,map_zero,lp.coeFn_zero,Pi.zero_apply,mul_zero]
  add_mem' := by
    intro x y hx hy n
    change fourierBasis.repr (x.2+y.2) n =
      ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierBasis.repr (x.1+y.1) n
    rw [map_add,map_add,lp.coeFn_add,lp.coeFn_add,Pi.add_apply,Pi.add_apply,hx n,hy n,mul_add]
  smul_mem' := by
    intro c x hx n
    change fourierBasis.repr (c • x.2) n =
      ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierBasis.repr (c • x.1) n
    rw [map_smul,map_smul,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,hx n,
      smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem mem_shiftedCircleGraph_iff {β : ℝ} (f g : LayeredCircleL2) :
    (f,g) ∈ ShiftedCircleGraph β ↔ ∀ n : ℤ, fourierCoeff g n =
      ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierCoeff f n := by
  change (∀ n : ℤ, fourierBasis.repr g n =
    ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierBasis.repr f n) ↔ _
  simp only [fourierBasis_repr]

def shiftedCircleValue (β : ℝ) : ShiftedCircleGraph β →ₗ[ℂ] LayeredCircleL2 :=
  (LinearMap.fst ℂ LayeredCircleL2 LayeredCircleL2).comp (ShiftedCircleGraph β).subtype

def shiftedCircleMomentum (β : ℝ) : ShiftedCircleGraph β →ₗ[ℂ] LayeredCircleL2 :=
  (LinearMap.snd ℂ LayeredCircleL2 LayeredCircleL2).comp (ShiftedCircleGraph β).subtype

theorem shiftedCircleMomentum_coeff {β : ℝ} (u : ShiftedCircleGraph β) (n : ℤ) :
    fourierCoeff (shiftedCircleMomentum β u) n =
      ((2*Real.pi*(n:ℝ)+β : ℝ):ℂ)*fourierCoeff (shiftedCircleValue β u) n :=
  (mem_shiftedCircleGraph_iff u.val.1 u.val.2).mp u.property n

theorem shiftedCircleValue_injective (β : ℝ) : Function.Injective (shiftedCircleValue β) := by
  intro u v h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply (fourierBasis : HilbertBasis ℤ ℂ LayeredCircleL2).repr.injective
    apply lp.ext
    funext n
    change fourierBasis.repr (shiftedCircleMomentum β u) n = fourierBasis.repr (shiftedCircleMomentum β v) n
    rw [fourierBasis_repr,fourierBasis_repr,shiftedCircleMomentum_coeff,shiftedCircleMomentum_coeff,h]

def shiftedCircleMass {β : ℝ} (u : ShiftedCircleGraph β) : ℝ :=
  ‖shiftedCircleValue β u‖^2

theorem shiftedCircleMass_nonneg {β : ℝ} (u : ShiftedCircleGraph β) : 0 ≤ shiftedCircleMass u :=
  sq_nonneg _

theorem shiftedCircleMass_pos {β : ℝ} {u : ShiftedCircleGraph β} (hu : u ≠ 0) :
    0 < shiftedCircleMass u := by
  have h : shiftedCircleValue β u ≠ 0 := fun h => hu ((shiftedCircleValue_injective β) (h.trans (map_zero _).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

/-- The actual circle pencil with potential (V+tB), where (t=q^2)
is the unfolded first-transverse channel parameter. -/
def shiftedCircleWeakForm {β : ℝ} (κ t : ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) (v u : ShiftedCircleGraph β) : ℂ :=
  (κ:ℂ)*inner ℂ (shiftedCircleMomentum β v) (shiftedCircleMomentum β u) +
    inner ℂ (shiftedCircleValue β v) (layeredCirclePotential V hV (shiftedCircleValue β u)) +
    (t:ℂ)*inner ℂ (shiftedCircleValue β v) (layeredCirclePotential B hB (shiftedCircleValue β u))

def shiftedCircleQuadratic {β : ℝ} (κ t : ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) (u : ShiftedCircleGraph β) : ℝ :=
  (shiftedCircleWeakForm κ t V B hV hB u u).re

theorem shiftedCircleQuadratic_zero {β : ℝ} (κ t : ℝ) (V B : UnitAddCircle → ℝ)
    (hV : Continuous V) (hB : Continuous B) :
    shiftedCircleQuadratic (β := β) κ t V B hV hB 0 = 0 := by
  simp only [shiftedCircleQuadratic,shiftedCircleWeakForm,map_zero,inner_zero_right,
    mul_zero,add_zero,Complex.zero_re]

theorem shiftedCircleMass_zero (β : ℝ) : shiftedCircleMass (β := β) 0 = 0 := by
  simp [shiftedCircleMass]

/-- The normalized channel form has the two exact affine slope bounds. -/
theorem shiftedCircleQuadratic_affine_bounds {β : ℝ} (κ : ℝ)
    (V B : UnitAddCircle → ℝ) (hV : Continuous V) (hB : Continuous B)
    {bmin bmax : ℝ} (hmin : ∀ z, bmin ≤ B z) (hmax : ∀ z, B z ≤ bmax)
    {s t : ℝ} (hst : s ≤ t) (u : ShiftedCircleGraph β) :
    shiftedCircleQuadratic κ s V B hV hB u+(t-s)*bmin*shiftedCircleMass u ≤
        shiftedCircleQuadratic κ t V B hV hB u ∧
      shiftedCircleQuadratic κ t V B hV hB u ≤
        shiftedCircleQuadratic κ s V B hV hB u+(t-s)*bmax*shiftedCircleMass u := by
  obtain ⟨hlo,hhi⟩ := layeredCirclePotential_inner_bounds B hB hmin hmax (shiftedCircleValue β u)
  have h1 := mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr hst)
  have h2 := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hst)
  simp only [shiftedCircleQuadratic,shiftedCircleWeakForm,shiftedCircleMass,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact ⟨by nlinarith only [h1],by nlinarith only [h2]⟩

end PeriodicAcoustic.Class41
