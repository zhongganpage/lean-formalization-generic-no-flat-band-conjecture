import PeriodicAcoustic.ScaledEntries
import Mathlib.Algebra.Order.Round

/-! Multiplication by a torus character identifies fibres differing by a
reciprocal lattice vector, with no assumption on the coefficient field. -/

noncomputable section

open MeasureTheory UnitAddTorus
open scoped ComplexConjugate

namespace PeriodicAcoustic

attribute [local instance] circleHaarMeasureSpace

private theorem char_mul_mem (r : Index) (f : CellL2) :
    MemLp (fun x => mFourier r x * f x) 2 (volume : Measure Cell) := by
  apply (Lp.memLp f).mul' (p := ⊤)
  exact memLp_top_of_bound (mFourier r).continuous.aestronglyMeasurable 1
    (.of_forall fun x => ((mFourier r).norm_coe_le_norm x).trans_eq mFourier_norm)

def charMul (r : Index) (f : CellL2) : CellL2 := (char_mul_mem r f).toLp _

theorem charMul_ae (r : Index) (f : CellL2) :
    ∀ᵐ x ∂(volume : Measure Cell), charMul r f x = mFourier r x * f x :=
  (char_mul_mem r f).coeFn_toLp

theorem charMul_coeff (r : Index) (f : CellL2) (n : Index) :
    mFourierCoeff (charMul r f) n = mFourierCoeff f (n - r) := by
  apply integral_congr_ae
  filter_upwards [charMul_ae r f] with x hx
  change mFourier (-n) x * charMul r f x = mFourier (-(n - r)) x * f x
  rw [hx, ← mul_assoc, ← mFourier_add, show -n + r = -(n - r) by abel]

private theorem charMul_ne {f : CellL2} (hf : f ≠ 0) (r : Index) : charMul r f ≠ 0 := by
  intro h
  apply hf
  apply mFourierBasis.repr.injective
  rw [map_zero]
  apply lp.ext
  funext n
  have hh := charMul_coeff r f (n + r)
  rw [add_sub_cancel_right, h, ← mFourierBasis_repr, map_zero] at hh
  simpa [mFourierBasis_repr] using hh.symm

private def shiftVector {k l : Phase} (r : Index) (h : ∀ i, l i = k i - 2 * Real.pi * (r i : ℝ))
    (v : FormVector k) : FormVector l where
  val := charMul r v.val
  grad i := charMul r (v.grad i)
  grad_coeff i n := by
    rw [charMul_coeff, charMul_coeff, v.grad_coeff]
    congr 2
    simp only [momentum, h, Pi.sub_apply, Int.cast_sub]
    ring

private theorem char_inner (r : Index) (x : Cell) (a b : ℂ) :
    inner ℂ a (mFourier r x * b) = inner ℂ (mFourier (-r) x * a) b := by
  simp only [RCLike.inner_apply, mFourier_neg, map_mul, Complex.conj_conj]
  ring

private theorem shift_present (A : Field) {k l : Phase} (r : Index)
    (h : ∀ i, l i = k i - 2 * Real.pi * (r i : ℝ)) (E : ℝ) :
    Present A k E → Present A l E := by
  have hback (i : Fin 3) : k i = l i - 2 * Real.pi * ((-r) i : ℝ) := by
    rw [h, Pi.neg_apply, Int.cast_neg]
    ring
  rintro ⟨u, hu, hw⟩
  refine ⟨shiftVector r h u, charMul_ne hu r, fun v => ?_⟩
  let v' := shiftVector (-r) hback v
  have hform : weakForm A v (shiftVector r h u) = weakForm A v' u := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun j => charMul_ae r (u.grad j)),
      ae_all_iff.mpr (fun j => charMul_ae (-r) (v.grad j))] with x hx hy
    simp only [pairing, shiftVector, v', hx, hy, char_inner]
  rw [hform, hw v']
  congr 1
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [charMul_ae r u.val, charMul_ae (-r) v.val] with x hx hy
  simp only [v', shiftVector, hx, hy, char_inner]

/-- Character multiplication identifies reciprocal translates of any weak fibre. -/
theorem present_physicalPhase_add_integer_iff (A : Field) (q : Phase) (r : Index) (E : ℝ) :
    Present A (physicalPhase (fun i => q i + (r i : ℝ))) E ↔ Present A (physicalPhase q) E := by
  constructor
  · apply shift_present A r
    intro i
    simp only [physicalPhase]
    ring
  · apply shift_present A (-r)
    intro i
    simp only [physicalPhase, Pi.neg_apply, Int.cast_neg]
    ring

/-- One phase in the closed Brillouin cube represents the entire weak point
spectrum of the original fibre. The rounding includes boundary phases. -/
theorem exists_zone_representative_all (A : Field) (k : Phase) :
    ∃ q : Phase, (∀ i, |q i| ≤ 1 / 2) ∧
      ∀ E : ℝ, Present A (physicalPhase q) E ↔ Present A k E := by
  let t : Phase := fun i => k i / (2 * Real.pi)
  let r : Index := fun i => round (t i)
  let q : Phase := fun i => t i - (r i : ℝ)
  refine ⟨q, fun i => abs_sub_round (t i), fun E => ?_⟩
  have heq : physicalPhase (fun i => q i + (r i : ℝ)) = k := by
    funext i
    dsimp [physicalPhase, q, t]
    field_simp [Real.pi_ne_zero]
    ring
  simpa only [heq] using (present_physicalPhase_add_integer_iff A q r E).symm

theorem exists_zone_representative (A : TrigTensor) (k : Phase) (E : ℝ) :
    ∃ q : Phase, (∀ i, |q i| ≤ 1 / 2) ∧
      (Present A.field (physicalPhase q) E ↔ Present A.field k E) := by
  obtain ⟨q, hq, h⟩ := exists_zone_representative_all A.field k
  exact ⟨q, hq, h E⟩

end PeriodicAcoustic
